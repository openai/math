//! Cheap cuts.
//!
//! Two tracks, F and B. Boolean at each state:
//!
//! - F high: cut forward.
//! - B LOW: cut backward.
//!
//! Each non-seam move a→b has directed cut penalty b→a on each
//! track: if b high and a low, this move needs blocker(s). On a seam
//! arc, unary penalties if F b high or B a low. When a pair is
//! challenged, additional penalties B b→F a on that challenge's arcs:
//! needs blocker if neither a cut forward nor b cut backward.
//!
//! If the sole target is the diagonal, often already the flood
//! reports a complete disconnect (no state reached both ways). Then
//! we only use one track, challenging the left (seam) extension:
//! seam penalties b high, a low. The resulting bits give a solution as
//! forward cut alone *or*, with those same penalties and blockers,
//! as backward cut alone. This also helps choose the sparser cut.
//!
//! Additionally prefer few nonconstant layers -- layer masks are
//! handled jointly by proof code. And sparse deviation from a
//! baseline (which also helps local/lazy solving). On two tracks,
//! baseline F all low, B all high. On disconnect, early layers low
//! and late layers high (estimate a bottleneck layer).

use super::*;

const F: usize = 0;
const BWD: usize = 1;
const MIX: i64 = 500;
const TOLL: i64 = 4;

/// A layer on one track.
#[derive(Clone, Copy, Default)]
struct Cell {
    /// Default bit value.
    high: bool,
    any: usize,
    all: usize,
}

#[derive(Default)]
struct Layout {
    /// State vertices (per track).
    v: Vec<[usize; 2]>,
    layer: [[Cell; 2]; 12],
}

/// Network scratch reused across column cuts.
#[derive(Default)]
pub(super) struct Cutter {
    layout: Layout,
    n: Network,
    prices: Prices,
}

/// Vertex IDs. Odd for high-default (paid when low).
/// 24 auxiliary per track then one per state.
fn vertex(j: usize, t: usize, high: bool) -> usize {
    4 * j + 2 * t + high as usize + 2
}

/// Forced values from flood, respecting track polarity.
fn forced(reach: [bool; 2], t: usize, single: bool) -> Option<bool> {
    if (single || t == F) && reach[F] {
        Some(false)
    } else if (single || t == BWD) && reach[BWD] {
        Some(true)
    } else {
        None
    }
}

/// Baseline threshold for single-track. Pick middle of separation
/// between forward extent and backward extent.
fn threshold(c: &ColumnCut) -> usize {
    let layers = c.layers();
    let reached = |p: Layer, t: usize| c.b.map.layer[p].iter().any(|&v| c.reach[v][t]);
    let a = layers.clone().take_while(|&p| reached(p, F)).count();
    let b = layers.take_while(|&p| !reached(p, BWD)).count();
    (a + b) / 2
}

/// Feasibility idea:
/// * If an arc admits no direct blocker, all three pairs are
///   present; this should be an arc of the solver walk.
/// * Two-track: for valid side choices, cutting all unreached
///   states works.
/// * Single: e.g. high for states not forward reached -- all live
///   seam arcs indeed go high→low because of disconnect.
impl Layout {
    fn start(&mut self, n: &mut Network, c: &ColumnCut, t: usize, single: bool) {
        let m = c.b.map;
        let mid = if single {
            threshold(c)
        } else if t == F {
            12
        } else {
            0
        };
        self.v.resize(m.states(), [0; 2]);

        for (i, p) in c.layers().enumerate() {
            let high = i >= mid;
            let mut fixed = false;
            for &s in &m.layer[p] {
                let x = vertex(24 + s, t, high);
                self.v[s][t] = match forced(c.reach[s], t, single) {
                    Some(v) if v == high => {
                        fixed = true;
                        if high { HI } else { LO }
                    }
                    Some(false) => {
                        n.add(x, LO, INF);
                        x
                    }
                    Some(true) => {
                        n.add(HI, x, INF);
                        x
                    }
                    None => x,
                }
            }

            // Any≥max, all≤min; mixed-layer penalty.
            let any = if fixed && high { HI } else { vertex(p, t, high) };
            let all = if fixed && !high { LO } else { vertex(12 + p, t, high) };
            n.add(any, all, MIX);
            self.layer[p][t] = Cell { high, any, all };
        }
    }

    fn cost(&self, n: &mut Network, p: &mut Prices, c: &ColumnCut, t: usize, mv: Move) {
        let m = c.b.map;
        let (a, b) = m.ends(mv);
        p.charge(n, self.v[b][t], self.v[a][t], c, m.edges(mv), mv.k());
    }

    /// Interior moves low-default → high-default. All others can
    /// be added lazily: whenever their penalty applies, either their
    /// source (high-default) or destination (low-default) is paid.
    fn boundary(&self, n: &mut Network, p: &mut Prices, c: &ColumnCut, t: usize) {
        let m = c.b.map;
        let mut prev = None;
        for h in c.layers() {
            if self.layer[h][t].high {
                if let Some(g) = prev {
                    for &v in &m.layer[h] {
                        for &mv in &m.incoming[v] {
                            let (u, _) = m.ends(mv);
                            if m.layer(u) == g && m.allows(mv, c.end) {
                                self.cost(n, p, c, t, mv);
                            }
                        }
                    }
                }
                return;
            }
            prev = Some(h);
        }
    }

    fn expand(&self, n: &mut Network, p: &mut Prices, c: &ColumnCut, x: usize) {
        let m = c.b.map;
        let t = ((x - 2) / 2) % 2;
        let j = (x - 2) / 4;
        if j < 24 {
            let h = j % 12;
            let cell = self.layer[h][t];
            if cell.high && x == cell.any {
                for &s in &m.layer[h] {
                    n.add(self.v[s][t], x, INF);
                }
            } else if !cell.high && x == cell.all {
                for &s in &m.layer[h] {
                    n.add(x, self.v[s][t], INF);
                }
            }
            return;
        }

        let s = j - 24;
        let cell = self.layer[m.layer(s)][t];
        let edges = if cell.high {
            n.add(cell.all, x, INF);
            &m.outgoing[s]
        } else {
            n.add(x, cell.any, INF);
            &m.incoming[s]
        };

        for &mv in edges {
            if !m.allows(mv, c.end) {
                continue;
            }
            let (a, b) = m.ends(mv);
            if c.seam(a, b) {
                continue;
            }
            // Allowed non-seam: layer unchanged or goes to next
            // layer. Thus here both defaults equal.
            debug_assert_eq!(self.layer[m.layer(a)][t].high, self.layer[m.layer(b)][t].high);
            self.cost(n, p, c, t, mv);
        }
    }

    /// Seam: if gap zero, geometry requires first ray = anchor.
    fn seam(&self, n: &mut Network, p: &mut Prices, c: &ColumnCut, single: bool) {
        let m = c.b.map;
        for &i in &m.challenge[c.b.y[c.x]][0] {
            let (a, b) = m.ends(m.edges[i].step(EQ));
            p.charge(n, self.v[b][F], LO, c, i..i + 1, EQ);
            let t = if single { F } else { BWD };
            p.charge(n, HI, self.v[a][t], c, i..i + 1, EQ);
        }
    }

    /// Two-track: choose a challenge side. Require no arc with
    /// infinite blocker cost and both responsible endpoint cuts
    /// forbidden. Prefer fewer hard obligations and immediate cost.
    fn target(&self, n: &mut Network, p: &mut Prices, c: &ColumnCut, pair: Pair) -> Why {
        let m = c.b.map;
        let Pair(x, d, y) = pair;
        let legs = &m.challenge[c.b.y[y]];
        let k = 2 - order(c.b.l.z[x], d, c.b.l.z[y]).unwrap();
        let mut best = None;

        'side: for side in 0..2 {
            let mut price = 0;
            for &i in &legs[side] {
                let w = p.quote(c, i, k);
                if w == INF {
                    let (a, b) = m.ends(m.edges[i].step(k));
                    if c.reach[a][F] && c.reach[b][BWD] {
                        continue 'side;
                    }
                    price += 160;
                } else {
                    price += w;
                }
            }
            if best.is_none_or(|(s, _)| s > price) {
                best = Some((price, side));
            }
        }

        let (_, side) = best.expect("at least one challenge failure");
        for &i in &legs[side] {
            let (a, b) = m.ends(m.edges[i].step(k));
            p.charge(n, self.v[b][BWD], self.v[a][F], c, i..i + 1, k);
        }
        if side == 0 { Why::PairJL } else { Why::PairJR }
    }
}

impl Cutter {
    pub fn solve(&mut self, c: &ColumnCut, d: &mut Desk, targets: &[Pair]) {
        let single = targets == [Pair::diag(c.x)] && !c.reach.iter().any(|r| *r == [true, true]);
        let Cutter { n, prices, layout } = self;
        n.clear_with_toll(TOLL);
        prices.clear(c.b.map);

        for t in 0..(if single { 1 } else { 2 }) {
            layout.start(n, c, t, single);
            layout.boundary(n, prices, c, t);
        }
        layout.seam(n, prices, c, single);

        let rank = c.b.stage.rank;
        for &pair in targets {
            let why = if single { Why::PairJL } else { layout.target(n, prices, c, pair) };
            d.out.simple(c.b.l.pairkey(pair), rank + 1, why);
        }

        let w = n.solve(|n, x| layout.expand(n, prices, c, x));
        assert!(w < INF, "no joint cut");
        prices.emit(c, n, d);
        self.log(c, d, single);
    }

    /// Full layer shortcut used by compact proofs:
    /// 7 in zone; signature field carries actual zone.
    fn log(&self, c: &ColumnCut, d: &mut Desk, single: bool) {
        let m = c.b.map;
        let high = |s: State, t: usize| self.n.high(self.layout.v[s][t]);
        let mut want = [true; 2];
        if single {
            // Orient for sparse logs.
            let mut n = [0; 2];
            for p in c.layers() {
                let verts = &m.layer[p];
                let a = verts.iter().filter(|&&s| high(s, F)).count();
                let b = verts.len() - a;
                n[F] += if b == 0 { 1 } else { a };
                n[BWD] += if a == 0 { 1 } else { b };
            }
            if n[F] <= n[BWD] {
                want[BWD] = false;
            } else {
                want[F] = false;
            }
        }

        let anchor = c.b.l.symkey(c.x);
        for dir in 0..2 {
            if !want[dir] {
                continue;
            }
            let fwd = dir == F;
            let cut = |s| high(s, if single { F } else { dir }) == fwd;
            for p in c.layers() {
                let z = p / 2;
                let gap = (z + p % 2 + 6 - c.slot) % 6;
                let mut add = |base| {
                    let state: usize = base | (gap << 19);
                    let tag = Bv::new(23, state * 2 + fwd as usize);
                    d.out.simple(tag.app(&anchor), c.b.stage.rank, Why::JReach);
                };

                let verts = &m.layer[p];
                if !verts.is_empty() && verts.iter().all(|&s| cut(s)) {
                    add(z | 7 << 16);
                } else {
                    for &s in verts {
                        if cut(s) {
                            add(m.base[s / 2]);
                        }
                    }
                }
            }
        }
    }
}
