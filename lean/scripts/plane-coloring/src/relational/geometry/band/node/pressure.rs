//! Pair pressure and mark maintenance between calls to angular sweep.
//!
//! Throughout, we record a gap-zero loss as a unary loss (`Sym`). Thus
//! there is no need to log other incident pair losses. Similarly Tune
//! losses already evident from pair constraints need no storage.

use super::*;
mod lex;

fn pair_ok(a: &Dyads, t: angle_support::Tune) -> bool {
    for j in 0..6 {
        for i in 0..=j {
            if !a.get(t[i] as I, 2 * (j - i), t[j] as I) {
                return false;
            }
        }
    }
    true
}

/// Synchronous edits grouped into reasons sharing a move.
struct Edit {
    next: Dyads,
    buckets: Vec<(u32, u64, Vec<u32>)>,
}

pub(super) fn negs(g: u16) -> u16 {
    (g & 1) | (g & !1).reverse_bits() >> 3
}

impl Edit {
    fn new(v: &VVert) -> Self {
        Self { next: v.a.clone(), buckets: vec![] }
    }

    fn propose(&mut self, why: u32, payload: u64) -> I {
        self.buckets.push((why, payload, vec![]));
        self.buckets.len() - 1
    }

    /// p,q in old domain. Pair loss inserted symmetrically. Return
    /// whether logged (might still be subsumed by a unary later).
    fn lose(&mut self, p: I, q: I, gaps: u16, k: I) -> bool {
        let ij = self.next.at(p, q);
        let mut kill = self.next.mat[ij] & gaps;
        if kill == 0 {
            return false;
        }
        // u state p dead if no self loop
        if !self.live(p) || !self.live(q) {
            return false;
        }
        if kill & 1 != 0 {
            debug_assert_eq!(p, q);
            kill = 1;
        } else if p == q {
            // omit larger gap if also killing its reverse
            kill &= 127 | !negs(kill);
        }
        let ji = self.next.at(q, p);
        self.next.mat[ij] &= !kill;
        self.next.mat[ji] &= !negs(kill);
        let rows = &mut self.buckets[k].2;
        for d in bits(kill as u64) {
            rows.push(loc(p, d, q));
        }
        true
    }

    fn live(&self, p: I) -> bool {
        self.next.get(p, 0, p)
    }

    fn commit(mut self, v: &mut VVert, log: &mut Local) {
        if self.buckets.iter().all(|z| z.2.is_empty()) {
            return;
        }
        let s = log.clock.tick();
        if v.a.ps.iter().any(|&p| !self.live(p)) {
            self.next.clean(v.t);
        }
        for (why, arg, mut xs) in std::mem::take(&mut self.buckets) {
            xs.retain(|&x| {
                x >> 10 & 15 == 0 || (self.live((x & 1023) as I) && self.live((x >> 14) as I))
            });
            log.batch(s, why, arg, &xs);
        }
        v.a = self.next;
    }
}

impl VVert {
    /// K-close the pair table. Only a single round needed as K
    /// is a group. We haven't been requiring K-invariance; but we
    /// do this on each final table before descending to children,
    /// so external consequences needn't look up ancestor cosets.
    pub(super) fn close(&mut self, log: &mut Local) {
        if self.sym.len() <= 1 {
            return;
        }
        let mut ed = Edit::new(self);
        let mut gs = vec![];
        for &g in &self.sym {
            if g == ID {
                continue;
            }
            let k = ed.propose(TURN, g.0 as u64);
            gs.push((k, g, &ty(self.t).perm[g.0]));
        }
        let ps = &self.a.ps;
        for &p in ps {
            for &(k, _, perm) in &gs {
                if self.a.ord[perm[p]] == 0 {
                    ed.lose(p, p, 1, k);
                    break;
                }
            }
        }
        for (i, &p) in ps.iter().enumerate() {
            if !ed.live(p) {
                continue;
            }
            for &q in &ps[..=i] {
                let mut live = self.a.gaps(p, q);
                if live == 0 || !ed.live(q) {
                    continue;
                }
                for &(k, g, perm) in &gs {
                    let mut ok = self.a.gaps(perm[p], perm[q]);
                    if g.rev() {
                        ok = negs(ok);
                    }
                    if live & !ok != 0 {
                        ed.lose(p, q, live & !ok, k);
                        live &= ok;
                        if live == 0 {
                            break;
                        }
                    }
                }
            }
        }
        ed.commit(self, log);
    }

    /// Refresh the mark subset sent out to other solvers. We prefer
    /// tight masks. On the current domain drop dominated marks, with
    /// ties going to the smaller mask (globally).
    fn refresh(&mut self, e: &[Entry]) {
        let dom = self.dom();
        let mut xs: Vec<_> = path(e, self.ctx)
            .filter(|&j| e[j].yes)
            .map(|j| {
                let d = &e[j];
                (j, d.mask.and(&dom), d.twice, size(&d.mask))
            })
            .collect();
        xs.sort_by_key(|&(_, s, b, n)| (size(&s), !b, n));
        self.n = 0;
        self.marks.clear();
        self.twice = 0;
        self.dot.fill(0);
        'next: for (z, &(i, s, b, _)) in xs.iter().enumerate() {
            if self.n == 27 {
                break;
            }
            for &(_, ref q, t, _) in &xs[..z] {
                if (!b || t) && subset(q, &s) {
                    continue 'next;
                }
            }
            self.marks.push(i);
            for p in e[i].mask.iter() {
                self.dot[p] |= 1 << self.n;
            }
            self.twice |= (b as u32) << self.n;
            self.n += 1;
        }
    }

    /// Check for death by absence of marker or angle.
    fn live_mark(&mut self, e: &[Entry], log: &mut Local) -> bool {
        let dom = self.dom();
        let m = path(e, self.ctx)
            .filter(|&j| e[j].yes && !e[j].mask.meets(&dom))
            .min_by_key(|&j| size(&e[j].mask));
        if m.is_some() || !dom.any() {
            log.empty(m.unwrap_or(self.t));
            self.retire();
            false
        } else {
            true
        }
    }

    /// Lexicographic pruning after a turn. While earlier yes answers
    /// still must be yes, any no answer must stay no because the chosen
    /// frame maximizes the path. K-membership is a simple sufficient
    /// condition for yes answers so far to survive. Otherwise keep
    /// going as long as we can deduce survival from other yes markers.
    /// For no answers, enforce that the mask isn't hit (or that no
    /// distinct pair hits it in the case of a twice question).
    ///
    /// For T/S tips, when making a new no child (just excluding
    /// another candidate), we can use the fast version: only that
    /// exclusion, up to K. Do the full calculation occasionally.
    fn rotate(&mut self, e: &[Entry], log: &mut Local, fast: bool) {
        let mut history: Vec<_> = path(e, self.ctx)
            .take(if fast { 1 } else { I::MAX })
            .take_while(|&j| e[j].parent.is_some())
            .collect();
        if history.is_empty() {
            return;
        }
        history.reverse();
        let dom = self.dom();
        let covers: Vec<_> = self.marks.iter().map(|&j| (j, e[j].mask.and(&dom))).collect();
        let mut ed = Edit::new(self);
        let s = log.clock.tick(); // credits, before losses
        let mut credits = vec![];
        let mut gs: Vec<_> = ty(self.t).sym.clone();
        // Prefer cheaper justifications. Try turns that stay in K longer.
        if !fast {
            gs.sort_by_cached_key(|g| {
                std::cmp::Reverse(history.iter().take_while(|&&j| e[j].sym.contains(g)).count())
            });
        }
        'turn: for g in gs {
            if fast && !e[e[self.ctx].parent.unwrap()].sym.contains(&g) {
                continue;
            }
            let map = &ty(self.t).perm[g.0];
            let inv = &ty(self.t).perm[g.inv().0];
            credits.clear();
            for &i in &history {
                let q = &e[i];
                if q.yes {
                    if !q.sym.contains(&g) {
                        let Some(&(j, _)) = covers.iter().find(|&&(j, ref m)| {
                            (!q.twice || e[j].twice) && m.iter().all(|p| q.mask.get(map[p]))
                        }) else {
                            continue 'turn;
                        };
                        credits.push((i, j));
                    }
                    continue;
                }
                let bits = || q.mask.iter().map(|z| inv[z]).filter(|&p| dom.get(p));
                let lazypayload = i as u64 | (g.0 as u64) << 24;

                let mut got = None;
                if !q.twice {
                    for p in bits() {
                        if ed.live(p) {
                            let k = *got.get_or_insert_with(|| ed.propose(NO, lazypayload));
                            ed.lose(p, p, 1, k);
                        }
                    }
                } else {
                    let ps: Vec<_> = bits().filter(|&p| ed.live(p)).collect();
                    for (ix, &p) in ps.iter().enumerate() {
                        for &r in &ps[..=ix] {
                            if ed.next.gaps(p, r) & !1 != 0 {
                                let k = *got.get_or_insert_with(|| ed.propose(NO, lazypayload));
                                ed.lose(p, r, !1, k);
                            }
                        }
                    }
                }
                if got.is_some() {
                    for (m, j) in credits.drain(..) {
                        log.credit(s, m, g, j);
                    }
                }
            }
        }
        ed.commit(self, log);
    }

    /// Complement capacity. A pivot yes on one icon forces at most
    /// two hits of its complementary icon. If both endpoints of a
    /// nontrivial gap consume it, every mandatory mark within it must
    /// be met right there. It is not necessary to select a particular
    /// pivot pipe.
    fn full(&mut self, e: &[Entry], log: &mut Local) {
        let yes = base_yes(self, e);
        let dom = self.dom();
        let mut ed = Edit::new(self);
        for i in path(e, self.ctx) {
            if !e[i].yes {
                continue;
            }
            let lane = e[i].lane.unwrap();
            if lane >= icons(self.t) || e[i].base {
                continue;
            }
            let Some(trigger) = yes[lane ^ 1] else {
                continue;
            };
            let m = &e[i].mask;
            let l = &lanes(self.t)[lane];
            let charged = l.all.and(&dom);
            let miss = diff(charged, m);
            if miss.any() {
                let k = ed.propose(FULL, i as u64 | (trigger as u64) << 24);
                for p in miss.iter() {
                    let second = if e[i].twice { &charged } else { &miss };
                    for q in second.iter() {
                        ed.lose(p, q, !1, k);
                    }
                }
            }
        }
        ed.commit(self, log);
    }

    /// Perturb one endpoint (or both, preserving an even gap).
    /// Simultaneous quiet pipes at the perturbed angles are guaranteed
    /// by padding. This catches many losses inexpensively.
    fn pad(&mut self, cat: &Catalog, log: &mut Local) {
        let mut ed = Edit::new(self);
        for k in 0..4 {
            ed.propose(HUSH, k);
        }
        let hush = &cat.quiet[self.t];
        for &p in &self.a.ps {
            let [l, r] = hush[p].map(|z| z as I);
            for &q in &self.a.ps {
                let both = self.a.gaps(p, q);
                if both == 0 {
                    continue;
                }
                for (k, x) in [l, r].into_iter().enumerate() {
                    let g = self.a.gaps(x, q);
                    // Move p to left if k=0: d even changes to d+1.
                    //                      right: d-1.
                    let odd = g & 0xaaa;
                    let even = if k == 0 { odd >> 1 } else { ((odd << 1) & 4095) | (odd >> 11) };
                    if both & !(odd | even) != 0 {
                        ed.lose(p, q, !(odd | even), k);
                    }
                    if both & 0x555 != 0 {
                        let g = self.a.gaps(x, hush[q][k] as I);
                        if both & !g & 0x555 != 0 {
                            ed.lose(p, q, !g & 0x555, k + 2);
                        }
                    }
                }
            }
        }
        ed.commit(self, log);
    }

    /// Triangle completion to any positive query: if p,q at gap d do
    /// not meet its required count, it must also be hit outside them.
    fn fill(&mut self, e: &[Entry], log: &mut Local) {
        if self.marks.is_empty() {
            return;
        }
        let dom = self.dom();
        let mut ed = Edit::new(self);
        let rows: Vec<_> = self
            .marks
            .iter()
            .map(|&j| {
                ed.propose(FIND, j as u64);
                e[j].mask.and(&dom).iter().collect::<Vec<_>>()
            })
            .collect();
        let all = (1 << self.n) - 1;
        for (i, &p) in self.a.ps.iter().enumerate() {
            if !ed.live(p) {
                continue;
            }
            for &q in self.a.ps[i..].iter() {
                let mut gaps = self.a.gaps(p, q);
                if gaps == 0 {
                    continue;
                }
                let one = self.dot[p] | self.dot[q];
                let both = self.dot[p] & self.dot[q];
                let mut missing = (all & !one) | (self.twice & !both);
                if p == q {
                    missing |= self.twice;
                }
                for j in bits(missing as u64) {
                    let mut need = if both >> j & 1 != 0 { gaps & 1 } else { gaps };
                    if need == 0 {
                        continue;
                    }
                    for &z in &rows[j] {
                        let left = self.a.gaps(p, z) & !1;
                        let right = self.a.gaps(z, q) & !1;
                        if left == 0 || right == 0 {
                            continue;
                        }
                        for d in bits(left as u64) {
                            need &= !sumset(d, right);
                        }
                        if need == 0 {
                            break;
                        }
                    }
                    if need != 0 {
                        ed.lose(p, q, need, j);
                        gaps &= !need;
                        if gaps == 0 {
                            break;
                        }
                    }
                }
            }
        }
        ed.commit(self, log);
    }

    /// Unary special case, useful for reducing what fill needs to log.
    fn self_fill(&mut self, e: &[Entry], log: &mut Local) {
        if self.marks.is_empty() {
            return;
        }
        let dom = self.dom();
        let mut ed = Edit::new(self);
        for &j in &self.marks {
            let cand = e[j].mask.and(&dom);
            let k = ed.propose(FIND, j as u64);
            for &p in &self.a.ps {
                if (e[j].twice || !cand.get(p)) && cand.iter().all(|z| self.a.gaps(p, z) & !1 == 0)
                {
                    ed.lose(p, p, 1, k);
                }
            }
        }
        ed.commit(self, log);
    }

    fn filter(&mut self, cat: &Catalog) {
        let a = &self.a;
        self.tunes.retain(|&id| pair_ok(a, cat.rec(self.t, id).tune));
    }

    fn sweep(&mut self, cat: &Catalog, log: &mut Local) {
        let s = log.clock.angular_node();
        let hit: Vec<u64> = self.dot.iter().map(|&x| x as u64).collect();
        let (a, tunes) = angle_support::node(
            cat,
            angle_support::Node {
                t: self.t,
                pair: &self.a,
                tunes: &self.tunes,
                marks: angle_support::Marks {
                    all: (1 << self.n) - 1,
                    twice: self.twice as u64,
                    hit: &hit,
                },
            },
        );
        if a.ps.is_empty() {
            log.sweep(self, s, true, &[], &[]);
            self.retire();
            return;
        }
        let mut pairs = vec![];
        let mut notes = vec![];
        for &p in &self.a.ps {
            if a.ord[p] == 0 {
                pairs.push(loc(p, 0, p));
            }
        }
        for (i, &p) in a.ps.iter().enumerate() {
            for &q in &a.ps[..=i] {
                let mut lost = self.a.gaps(p, q) & !a.gaps(p, q);
                if p == q {
                    lost &= 127;
                }
                for d in bits(lost as u64) {
                    pairs.push(loc(p, d, q));
                }
            }
        }
        if tunes.len() < self.tunes.len() {
            let mut i = 0;
            for &id in &self.tunes {
                if tunes.get(i) == Some(&id) {
                    i += 1;
                } else if pair_ok(&a, cat.rec(self.t, id).tune) {
                    notes.push(id);
                }
            }
        }
        log.sweep(self, s, false, &pairs, &notes);
        self.a = a;
        self.tunes = tunes;
    }

    fn hash(&self) -> u64 {
        // Solver heuristic to skip if unchanged. Collision is fine;
        // deterministic integer fingerprint.
        let mut h = 0_u64;
        let mut add = |x: u64| h = (h ^ x).wrapping_mul(0x9e3779b97f4a7c15);
        for &p in &self.a.ps {
            add(p as u64);
        }
        for &g in &self.a.mat {
            add(g as u64);
        }
        for &t in &self.tunes {
            add(t as u64);
        }
        h
    }

    fn lite(&mut self, e: &[Entry], cat: &Catalog, log: &mut Local) -> bool {
        if !self.live_mark(e, log) {
            return false;
        }
        self.refresh(e);
        self.rotate(e, log, false);
        self.self_fill(e, log);
        if self.t < T {
            self.full(e, log);
            self.pad(cat, log);
        }
        if !self.live_mark(e, log) {
            return false;
        }
        if self.t == D && solve::lex() {
            lex::prune(self, e, log);
            if !self.live_mark(e, log) {
                return false;
            }
        }
        self.fill(e, log);
        if !self.live_mark(e, log) {
            return false;
        }
        self.filter(cat);
        true
    }

    pub(super) fn press(&mut self, e: &[Entry], cat: &Catalog, log: &mut Local, light: bool) {
        if self.dark(log) {
            return;
        }
        let light = light && self.t < T;
        let full = self.hash() ^ (2 * u64::from(solve::lex()));
        if light && self.cache == Some(full) {
            return;
        }
        let h = full ^ light as u64;
        if self.cache == Some(h) {
            return;
        }
        self.cache = Some(h);
        if !self.lite(e, cat, log) {
            return;
        }
        if self.t < T && !light {
            self.sweep(cat, log);
            // Sweep may leave tunes not compatible with new pairs;
            // remove freely by projection.
            if self.live {
                self.filter(cat);
            }
        }
    }

    /// New context.
    pub(super) fn entered(&mut self, e: &[Entry], cat: &Catalog, log: &mut Local) {
        let no_tip = self.t >= T && !e[self.ctx].yes;
        if no_tip {
            // Immediate no ban for candidates. Necessary for progress
            // of bell expansion? tip excludes path anyway. No new
            // positive markers so can keep inherited dot data.
            self.rotate(e, log, true);
            self.live_mark(e, log);
        } else {
            self.lite(e, cat, log);
            if self.live && self.tunes.capacity() > self.tunes.len() * 2 {
                self.tunes.shrink_to_fit();
            }
        }
        if self.live {
            self.dark(log);
        }
        self.cache = None;
    }
}

/// Some symbol must provide a transition through the aisle, by two
/// blocker challenges and regularity. Payload two pairs of blockers,
/// aisle pair, complement. Start blockers inside aisle, end outside it.
fn aisles(t: I) -> &'static [(Mask, u64)] {
    static TABLE: OnceLock<[Vec<(Mask, u64)>; 2]> = OnceLock::new();
    &TABLE.get_or_init(|| {
        from_fn(|t| {
            let mut pairs = vec![[5, 5], [10, 10]];
            if t == P {
                pairs.clear();
                for a in [5, 9, 10, 18, 20] {
                    for b in [5, 9, 10, 18, 20] {
                        if a < b {
                            pairs.push([a, b]);
                        }
                    }
                }
            }
            let pack = |[a, b]: [Color; 2]| a as u64 | ((b as u64) << 6);
            let mut out = vec![];
            for cut in &pairs {
                let other = *pairs
                    .iter()
                    .find(|pair| !cut.contains(&pair[0]) && !cut.contains(&pair[1]))
                    .unwrap();

                for (a, b, f) in [(*cut, other, false), (other, *cut, true)] {
                    let payload =
                        pack(a) | (pack(b) << 12) | (pack(*cut) << 24) | ((f as u64) << 36);
                    let pipes = ty(t)
                        .p
                        .iter()
                        .enumerate()
                        .filter_map(|(i, p)| {
                            (cut.contains(&p.l) != f && cut.contains(&p.r) == f).then_some(i)
                        })
                        .collect();
                    out.push((pipes, payload));
                }
            }
            out
        })
    })[t]
}

impl VVert {
    fn dark(&mut self, log: &mut Local) -> bool {
        if self.t >= T || !solve::spark() {
            return false;
        }
        let dom = self.dom();
        for &(ref mask, payload) in aisles(self.t) {
            if !mask.meets(&dom) {
                let stamp = log.clock.tick();
                log.batch(stamp, SPARK, payload, &[0]);
                self.retire();
                return true;
            }
        }
        false
    }
}
