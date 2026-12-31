//! Given targets, recursively pick first-failure reasons.
//!
//! Process stages from last back to first. Ranks increase *forward*,
//! including substeps within a stage. The only tied-rank citations we
//! need here are in reachability (strict decrease in hidden path length).
//!
//! Use one batch per job (as in normal retro) so choices of dependencies
//! reproduce in compact proof builds.

use super::*;

mod network;
mod parallel;
mod serial;
mod sweep;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
enum Want {
    Symbol(X),
    Pair(Pair),
    Beat(Beat),
}

impl Want {
    fn dead(self, l: &Local, s: &Snapshot) -> bool {
        match self {
            Want::Symbol(x) => !s.live[x],
            Want::Pair(p) => !s.pair(l, p),
            Want::Beat(b) => !s.beat(l, b),
        }
    }
}

#[derive(Default)]
struct Deletes {
    sym: Vec<X>,
    pair: Vec<Pair>,
    beat: Vec<Beat>,
}

struct Desk<'a, 'o> {
    l: &'a Local<'a>,
    out: &'a mut Output<'o>,
    /// Pending through the post-state.
    /// Always valid pairs and known dead.
    wants: std::collections::BTreeSet<Want>,
    history: &'a History,
    serial_ports: std::collections::HashSet<(Ep, u16, Gap, u16)>,
    outsiders: std::collections::BTreeSet<usize>,
}

impl Desk<'_, '_> {
    fn go(&mut self, stage: &Stage, post: &Snapshot) {
        let l = self.l;
        let pre = &stage.pre;
        let mut deletes = Deletes::default();
        let mut endpoint = vec![false; l.count()];

        self.wants.retain(|&w| {
            debug_assert!(w.dead(l, post));
            if w.dead(l, pre) {
                return true;
            }

            match w {
                Want::Symbol(x) => endpoint[x] = true,
                Want::Pair(p) => {
                    // Implicit trimming. Charge last, cite the symbol
                    // removed at the same stage.
                    if !post.live[p.0] || !post.live[p.2] {
                        self.out.simple(l.pairkey(p), stage.rank + 6, Why::PairSym);
                        endpoint[if !post.live[p.0] { p.0 } else { p.2 }] = true;
                    } else {
                        deletes.pair.push(p);
                    }
                }
                Want::Beat(b) => deletes.beat.push(b),
            }
            false
        });
        deletes.sym.extend((0..endpoint.len()).filter(|&x| endpoint[x]));

        if deletes.sym.is_empty() && deletes.pair.is_empty() && deletes.beat.is_empty() {
            return;
        }

        match stage.action {
            Action::PairInput => {
                for p in deletes.pair {
                    // Initial pin relation (for compatible d) is exactly
                    // the intersection of both port pairs and any
                    // accumulated root-pair constraints. Go straight
                    // to the underlying ban rather than keep an extra
                    // Prior record specific to the pin context.
                    let Pair(x, d, y) = p;
                    if l.node() {
                        self.out.prior(l.pairkey(p), l.base, Pred::Pair);
                    } else if !self.port_block(p, true) {
                        // Such a pair can't itself be one of the allowed
                        // targets for Pin jobs (fresh active losses only).
                        self.out.root(l.symbol[x].to_usize(), d, l.symbol[y].to_usize());
                    }
                }
            }
            Action::Meet => {
                for p in deletes.pair {
                    assert!(!pre.pair(l, p.swap()));
                    self.out.simple(l.pairkey(p), stage.rank, Why::PairSwap);
                    self.wants.insert(Want::Pair(p.swap()));
                }
            }
            Action::Diag => {
                for x in deletes.sym {
                    assert!(!pre.pair(l, Pair::diag(x)));
                    self.out.simple(l.symkey(x), stage.rank, Why::SymDiag);
                    self.wants.insert(Want::Pair(Pair::diag(x)));
                }
            }

            Action::Serial => self.serial(stage, deletes),
            Action::Joint => self.joint(stage, deletes),
            Action::Mark => {
                if !deletes.sym.is_empty() {
                    self.failed_mark(None, stage.rank, pre);
                    for x in deletes.sym {
                        self.out.simple(l.symkey(x), stage.rank + 1, Why::SymEmpty);
                    }
                }
                let mut last = None;
                for p in deletes.pair {
                    if Some(p.0) != last {
                        last = Some(p.0);
                        self.failed_mark(last, stage.rank, pre);
                    }
                    self.out.simple(l.pairkey(p), stage.rank + 1, Why::PairSym);
                }
            }
            Action::Parallel(i, trim) => self.parallel(i, trim, stage, post, deletes),
        }
    }

    /// A required serial arc is unavailable in s. Demand the blocker
    /// (or if cheaply infeasible, no demand).
    fn no_arc(&mut self, s: &Snapshot, col: Col, y: X, d: Gap) {
        if let Some(x) = col {
            let p = Pair(x, d, y);
            if !self.l.valid(p) {
                return;
            }
            assert!(!s.pair(self.l, p));
            if !self.l.node() && self.port_block(p, s.live[y]) {
                return;
            }
            if s.live[y] || (self.history.focus.is_some() && !self.history.death(self.l, p).1) {
                self.wants.insert(Want::Pair(p));
            } else {
                self.wants.insert(Want::Symbol(y));
            }
        } else if self.l.geo.pin(self.l.z[y]) == d {
            assert!(!s.live[y]);
            self.wants.insert(Want::Symbol(y));
        }
    }

    /// Can go directly from the failed challenge to a static
    /// incompatibility or a port incompatibility via E.pair_port,
    /// avoiding the need to record an explicit exclusion of this
    /// E.Pair. We use this in serial witness (thus SReach and
    /// NoteSymbols) and symbol mark reasons.
    fn port_block(&mut self, Pair(x, d, y): Pair, allow_demand: bool) -> bool {
        let l = self.l;
        let mut best = None;
        for (i, e) in l.ends.iter().enumerate() {
            let p = e.e.p[x];
            let q = e.e.p[y];
            let g = if e.e.rev { neg(d) } else { d };
            if !source().pair[e.e.t][p][g].get(q) {
                return true;
            }
            let (k, a) = e.port.as_ref().unwrap();
            if allow_demand && !a.get(p, g, q) {
                // Prefer older nodes.
                let opt = (k.to_usize(), (i, short(p), g, short(q)));
                if best.is_none_or(|b| opt < b) {
                    best = Some(opt);
                }
            }
        }
        let Some((_, target)) = best else {
            return false;
        };
        if self.serial_ports.insert(target) {
            let (i, p, g, q) = target;
            self.out.prior(l.portpair(i, p, g, q), l.base, Pred::PortPair);
        }
        true
    }

    /// Exclude Has (for no column) or the column anchor symbol, using
    /// a mark which lacks witnesses in s.
    fn failed_mark(&mut self, col: Col, rank: Stamp, s: &Snapshot) {
        let l = self.l;
        let mut unmet = l.obl.need;
        for y in 0..l.count() {
            let hit = l.obl.hit[y] & unmet;
            if hit == 0 || !s.live[y] {
                continue;
            }
            match col {
                None => unmet &= !hit,
                Some(x) => {
                    for d in 0..12 {
                        if s.pair(l, Pair(x, d, y)) {
                            unmet &= !(hit & l.mark_gap(d));
                        }
                    }
                }
            }
        }

        let m = if self.history.focus.is_some() {
            cheap(l, self.history, col, unmet)
        } else {
            choose(l, unmet)
        };
        let demand = l.mark(m);
        if let Some(x) = col {
            self.out.add(l.symkey(x), rank, Why::SymMark, demand.clone());
        } else {
            self.out.add(l.key.clone(), rank, Why::HasMark, demand.clone());
        }
        self.out.select(boundary::Sel::Mark(demand));
        for y in 0..l.count() {
            if l.obl.hit[y] >> m & 1 != 0 {
                if col.is_none() {
                    assert!(!s.live[y]);
                    self.wants.insert(Want::Symbol(y));
                } else {
                    for d in 0..12 {
                        if l.mark_gap(d) >> m & 1 != 0 {
                            self.no_arc(s, col, y, d);
                        }
                    }
                }
            }
        }
    }
}

impl Local<'_> {
    fn mark_gap(&self, d: Gap) -> u128 {
        let mut can = self.obl.need;
        if d % 2 == 0 {
            can &= !self.obl.odd;
        }
        if d == 0 {
            can &= !self.obl.twice;
        }
        can
    }
}

/// Tiebreaking among missing marks. Prefer a challenge whose
/// dependencies all died early. This also takes care of using an
/// early Has Mark failure when everything's dead in the final state.
fn cheap(l: &Local, h: &History, col: Col, opts: u128) -> usize {
    if opts.count_ones() == 1 {
        return opts.trailing_zeros() as usize;
    }

    let mut cost = [(0usize, 0usize); 128];
    let mut add = |mask, death| {
        marks::bits128(mask, |j| {
            cost[j].0 = cost[j].0.max(death);
            cost[j].1 += death + 1;
        })
    };
    for y in 0..l.count() {
        let hit = opts & l.obl.hit[y];
        if hit == 0 {
            continue;
        }
        if let Some(x) = col {
            for d in 0..12 {
                let need = hit & l.mark_gap(d);
                let p = Pair(x, d, y);
                if need != 0 && l.valid(p) {
                    add(need, h.death(l, p).0);
                }
            }
        } else {
            add(hit, h.stages.partition_point(|st| st.pre.live[y]));
        }
    }
    l.order.iter().copied().filter(|&j| opts >> j & 1 != 0).min_by_key(|&j| cost[j]).unwrap()
}

fn choose(l: &Local, options: u128) -> usize {
    *l.order.iter().find(|&&i| options >> i & 1 != 0).unwrap()
}

pub(super) fn run(l: &Local, h: &History, targets: &[(Pred, Bv)], out: &mut Output) {
    let mut d = Desk {
        l,
        out,
        wants: Default::default(),
        history: h,
        serial_ports: Default::default(),
        outsiders: Default::default(),
    };
    d.targets(targets);
    let mut post = &h.current;
    for st in h.stages.iter().rev() {
        if d.wants.is_empty() {
            return;
        }
        d.go(st, post);
        post = &st.pre;
    }
    for w in d.wants {
        assert!(w.dead(l, post), "invalid angular demand {w:?} at {:?}", l.key);
        let Want::Beat(b) = w else { unreachable!() };
        d.out.prior(l.portbeat(b.i, b.id), l.base, Pred::PortBeat);
        d.out.simple(l.beatkey(b), l.base + 1, Why::BeatPort);
    }
}

impl Local<'_> {
    fn parse_beat(&self, key: &Bv) -> Option<(Beat, usize)> {
        let k = self.key.w();
        let i = key.extract(k, 2).to_usize();
        let site = self.ends.get(i)?;
        site.e.track?;
        let mut tune = [0; 6];
        for j in 0..6 {
            let q = key.extract(k + 2 + 12 * j, 12).to_usize();
            if q >> 10 != site.e.t {
                return None;
            }
            tune[j] = short(q % 1024);
        }
        let (id, j) = site.cat().find(tune)?;
        let slot = site.step((6 - j) % 6);
        let zone = key.extract(k + 74, 8);
        let z0 = (0..self.geo.nz()).find(|&z| self.geo.encode(z) == zone)?;
        Some((Beat { i, id, z: self.geo.shift(z0, slot) }, slot))
    }
}

impl Desk<'_, '_> {
    /// Conservative target interface: ignore junk demands.
    fn targets(&mut self, targets: &[(Pred, Bv)]) {
        let l = self.l;
        let k = l.key.w();
        let w = l.symbol_w;
        let syms: HashMap<_, _> = (0..l.count()).map(|i| (l.symbol[i].clone(), i)).collect();
        assert_eq!(syms.len(), l.count());
        let fin = &self.history.current;
        let empty = !fin.live.iter().any(|b| *b);
        let mut needs_empty = false;
        for (p, key) in targets {
            if key.resize(k) != l.key {
                continue;
            }
            match p {
                Pred::Has => {
                    needs_empty |= empty;
                }
                Pred::Sym => {
                    if let Some(&x) = syms.get(&key.extract(k, w)) {
                        if !fin.live[x] {
                            self.wants.insert(Want::Symbol(x));
                        }
                    }
                }
                Pred::Pair => {
                    let Some(&x) = syms.get(&key.extract(k, w)) else { continue };
                    let Some(&y) = syms.get(&key.extract(k + w + 4, w)) else { continue };
                    let p = Pair(x, key.extract(k + w, 4).to_usize(), y);
                    if l.valid(p) && !fin.pair(l, p) {
                        self.wants.insert(Want::Pair(p));
                    }
                }
                Pred::Beat => {
                    if let Some((b, j)) = l.parse_beat(key) {
                        if !fin.beat(l, b) {
                            self.wants.insert(Want::Beat(b));
                            if j != 0 {
                                self.out.add(key.clone(), l.top - 3, Why::BeatRot, slot(j));
                            }
                        } else if empty {
                            needs_empty = true;
                            self.out.simple(key.clone(), l.top - 3, Why::BeatEmpty);
                        }
                    }
                }
                _ => unreachable!(),
            }
        }
        if needs_empty {
            self.failed_mark(None, l.top - 4, fin);
        }
    }
}

impl Output<'_> {
    /// Use a prior root pair loss. Both ray ids still in lane, gap valid;
    /// one BANS token live in Full (lower rank) and delivered in Compact
    /// by E.RootBan.
    fn root(&mut self, x: usize, d: usize, y: usize) {
        self.sink.root.push(x | d << 18 | y << 22);
    }
}
