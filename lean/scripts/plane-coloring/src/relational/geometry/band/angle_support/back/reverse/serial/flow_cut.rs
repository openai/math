//! Min-costed-cuts heuristic to choose unreachability witnesses.
//!
//! For a demanded column and stage, pick cuts of states "unreachable"
//! W (one per direction). In that direction of the sweep it suffices
//! to exclude:
//!   * seed arcs ending in W
//!   * other arcs from outside W ending in W.
//! The exclusions are given costs (infinite for arcs that the solver
//! relied on). Every target arc of the column requires its initial state
//! to be in W, in **either** direction. These objectives can all be
//! expressed appropriately on a network, if denoting W at each state
//! by opposite polarities for the two directions. Keep it sparse by
//! grouping parallel arcs.
//!
//! We will use the static universe (all rays on spine), not just arcs
//! from the solver's pool of candidates, to account for costs and
//! required exclusions. The method here is specific to prefix E,
//! assuming the usual ray id order (also used by joint sweep).
//!
//! Only for our fixed finite instances. Like elsewhere, untrusted;
//! we don't need correctness/optimality of any strategy for soundness.
//! If an exclusion isn't valid or some arc wasn't accounted for,
//! generating a proof may fail.

use super::*;
use crate::geometry::band::angle_support::joint as joint_sweep;
use compact::joint::adjacency;
use std::sync::OnceLock;

/// Global ray id.
type Y = usize;

use network::{HI, INF, LO, Network};

/// Topology normalized by shifting anchor slot to zero:
/// `d` in table is actual gap + twice anchor slot.
///
/// A state code packs cell pair (one of 12) and two tones (8 bits).
/// Indeed, absolute and shifted-gap cells are either the same or
/// gap-cell is one greater modulo 6.
const N: usize = 12 << 8;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Arc {
    ends: [u16; 2],
    d: Gap,
    y: Y,
}

struct Topology {
    t: [usize; 2],
    arcs: Vec<Arc>,
    all: Vec<u64>,
}

fn state(t: [usize; 2], r: Ray, d: Gap, dir: bool) -> usize {
    let a = cell(r.d, dir);
    let b = cell(d, dir);
    debug_assert!(a == b || (a + 1) % 6 == b);
    joint_sweep::sig(t, r, dir) | ((a + 6 * usize::from(a != b)) << 8)
}

/// Actual SReach state code in proof.
fn code(i: usize, slot: usize) -> usize {
    let c = i >> 8;
    let b = (c + c / 6 + 6 - slot) % 6;
    (i & 255) | ((c % 6) << 16) | (b << 22)
}

impl Topology {
    /// Two templates per spine: anchor in open or fixed layer.
    /// Also use fixed (and slot 0) when there is no anchor.
    fn get(sp: usize, open: bool) -> &'static Self {
        static CACHE: OnceLock<Vec<OnceLock<Topology>>> = OnceLock::new();
        let v = CACHE.get_or_init(|| (0..2 * book().sp.len()).map(|_| OnceLock::new()).collect());
        v[sp * 2 + usize::from(open)].get_or_init(|| Self::build(sp, open))
    }

    fn build(sp: usize, open: bool) -> Self {
        let a = zone(if open { 0 } else { 6 });
        let t = book().sp[sp].map(|p| p.t);
        let mut all = vec![];
        for y in adjacency().spine[sp].clone() {
            let r = adjacency().rays[y];
            let b = Zone { slot: r.slot(), layer: usize::from(r.end()) };
            for k in a.orders(b) {
                let d = gap(0, b.slot, k);
                let ends = [false, true].map(|j| state(t, r, d, j));
                if ends[0] != ends[1] {
                    all.push(Arc { ends: ends.map(|i| i as u16), d, y });
                } else {
                    assert_eq!(d % 2, 1);
                }
            }
        }

        all.sort_unstable();
        all.shrink_to_fit();
        let bits = all.chunks(64).map(|c| u64::MAX >> (64 - c.len())).collect();
        Topology { t, arcs: all, all: bits }
    }

    fn allow(&self, x: Option<Y>, slot: usize) -> &[u64] {
        static RAW: OnceLock<Vec<OnceLock<Vec<u64>>>> = OnceLock::new();
        let Some(x) = x else { return &self.all };
        let r = &adjacency().rays;
        let v = RAW.get_or_init(|| (0..r.len()).map(|_| OnceLock::new()).collect());
        v[x].get_or_init(|| {
            let rows = [0, 1].map(|j| &source().pair[self.t[j]][r[x].q[j]]);
            self.arcs
                .chunks(64)
                .map(|chunk| {
                    let mut b = 0;
                    for (i, a) in chunk.iter().enumerate() {
                        let d = (a.d + 12 - 2 * slot) % 12;
                        let y = a.y;
                        let ok0 = rows[0][d].get(r[y].q[0]);
                        let ok1 = rows[1][d].get(r[y].q[1]);
                        let ok = ok0 & ok1 & (d != 0 || x == y);
                        b |= u64::from(ok) << i;
                    }
                    b
                })
                .collect()
        })
    }
}

struct Edge {
    left: u16,
    right: u16,
    d: Gap,
    cost: i64,
    start: usize,
}

const CELLS: usize = N >> 8;

#[derive(Default)]
struct Scratch {
    edges: Vec<Edge>,
    labels: Vec<Y>,
    ends: Vec<[usize; 2]>, // targets
    active: [Vec<usize>; CELLS],
    seen: Vec<bool>,
    net: Network,
}

fn b(i: usize) -> usize {
    2 * i + 3
}
fn f(i: usize) -> usize {
    2 * i + 2
}

impl Scratch {
    fn touch(&mut self, i: usize) {
        if !self.seen[i] {
            self.seen[i] = true;
            self.active[i >> 8].push(i);
        }
    }
}

struct Problem<'a> {
    stage: &'a Stage,
    l: &'a Local<'a>,
    col: Col,
    slot: usize,
    g: &'a Topology,
    targets: &'a [(X, Gap)],
    start: Y,
    local: &'a [X],
    ids: &'a [Y],
}

impl Problem<'_> {
    fn target(&self, y: X, d: Gap) -> [usize; 2] {
        let r = adjacency().rays[self.ids[y]];
        let d = (d + 2 * self.slot) % 12;
        [false, true].map(|j| state(self.g.t, r, d, j))
    }

    /// Special case: to remove the unique seed arc. A cut with
    /// right endpoint low and left endpoint high separates them:
    /// we forbid non-seed arcs low→high. Same boundary whether
    /// proving with forward reach or backward reach.
    fn diag(&self) -> bool {
        self.col.is_some() && self.targets.len() == 1 && self.targets[0].1 == 0
    }

    fn cost(&self, v: X, d: Gap) -> i64 {
        if v == NIL {
            return 4;
        }
        let s = &self.stage.pre;
        if !s.live[v] {
            return 20;
        }
        if s.carries(self.l, self.col, v, d) {
            return INF;
        }
        let x = self.col.unwrap();
        for e in &self.l.ends {
            let (_, a) = e.port.as_ref().unwrap();
            let g = if e.e.rev { neg(d) } else { d };
            if !a.get(e.e.p[x], g, e.e.p[v]) {
                return 12;
            }
        }
        80
    }

    fn prepare(&self, w: &mut Scratch) {
        w.edges.clear();
        w.labels.clear();
        w.ends.clear();
        for a in &mut w.active {
            a.clear();
        }
        w.seen.resize(N, false);
        w.seen.fill(false);

        for &(y, d) in self.targets {
            let ends = self.target(y, d);
            for i in ends {
                w.touch(i);
            }
            w.ends.push(ends);
        }

        let mut previous = [u16::MAX; 2];
        let allow = self.g.allow(self.col.map(|x| self.ids[x]), self.slot);
        for (chunk, &word) in allow.iter().enumerate() {
            let mut b = word;
            while b != 0 {
                let a = self.g.arcs[chunk * 64 + b.trailing_zeros() as usize];
                b &= b - 1;

                let y = a.y;
                if self.l.death.is_some_and(|t| t[y] <= self.l.base) {
                    continue;
                }
                let d = (a.d + 12 - 2 * self.slot) % 12;
                if a.ends != previous {
                    let [left, right] = a.ends;
                    w.edges.push(Edge { left, right, d, cost: 0, start: w.labels.len() });
                    w.touch(left as usize);
                    w.touch(right as usize);
                    previous = a.ends;
                }
                let e = w.edges.last_mut().unwrap();
                assert_eq!(e.d, d);
                if e.cost < INF {
                    w.labels.push(y);
                    e.cost += self.cost(self.local[y - self.start], d);
                }
            }
        }
    }

    fn solve(&self, w: &mut Scratch) {
        let diag = self.diag();
        let net = &mut w.net;
        net.clear();
        for &[l, r] in &w.ends {
            if diag {
                net.add(HI, f(l), INF);
                net.add(f(r), LO, INF);
            } else {
                net.add(b(r), f(l), INF);
            }
        }
        for e in &w.edges {
            let seed = e.d == 0;
            let l = e.left as usize;
            let r = e.right as usize;
            net.add(f(r), if seed { LO } else { f(l) }, e.cost);
            if !diag {
                net.add(if seed { HI } else { b(r) }, b(l), e.cost);
            }
        }

        // Discourage partial layers (= nonconstant cell potentials).
        // In non-diag case, also charge for using the cell at all.
        for (c, a) in w.active.iter().enumerate() {
            if a.is_empty() {
                continue;
            }
            let j = N + 2 * c;
            let max = j;
            let min = j + 1;
            net.add(f(max), f(min), 24);
            if !diag {
                net.add(b(max), b(min), 24);
                net.add(f(max), LO, 20);
                net.add(HI, b(min), 20);
            }
            for &i in a {
                net.add(f(i), f(max), INF);
                net.add(f(min), f(i), INF);
                if !diag {
                    net.add(b(i), b(max), INF);
                    net.add(b(min), b(i), INF);
                }
            }
        }

        let optimum = net.solve(|_, _| {});
        assert!(optimum < INF, "no cut");
    }

    fn emit(&self, w: &Scratch, desk: &mut Desk) {
        let diag = self.diag();

        let red = |dir: bool, i: usize| {
            if dir { w.net.high(f(i)) } else { !w.net.high(if diag { f(i) } else { b(i) }) }
        };
        let fee = |dir| {
            w.active
                .iter()
                .map(|a| {
                    let n = a.iter().filter(|&&i| red(dir, i)).count();
                    if n == 0 {
                        0
                    } else if n == a.len() {
                        4
                    } else {
                        4 + n
                    }
                })
                .sum::<usize>()
        };
        let fw = !diag || fee(true) <= fee(false);
        let bw = !diag || !fw;
        let rank = self.stage.rank;
        for (&(y, d), &[l, r]) in self.targets.iter().zip(&w.ends) {
            let dir = fw && red(true, l);
            assert!(dir || (bw && red(false, r)));
            let (k, reason) = match self.col {
                None => (self.l.symkey(y), Why::SymReach),
                Some(x) => (self.l.pairkey(Pair(x, d, y)), Why::PairReach),
            };
            desk.out.add(k, rank + 1, reason, Bv::bool(dir));
        }

        let kd = self.l.colkey(self.col);
        for (dir, use_dir) in [(true, fw), (false, bw)] {
            if !use_dir {
                continue;
            }
            let mut emit = |state_code| {
                let k = Bv::new(25, state_code).app(&Bv::bool(dir)).app(&kd);
                desk.out.simple(k, rank, Why::SReach);
            };
            for (c, a) in w.active.iter().enumerate() {
                // If everything active is red, all 256 possible
                // states in this cell can be red. Encode by bit 15.
                if a.is_empty() {
                    continue;
                }
                if a.iter().all(|&i| red(dir, i)) {
                    emit(code(c << 8, self.slot) | (1 << 15));
                    continue;
                }
                for &i in a {
                    if red(dir, i) {
                        emit(code(i, self.slot));
                    }
                }
            }
        }

        for (j, e) in w.edges.iter().enumerate() {
            let l = e.left as usize;
            let r = e.right as usize;
            let seed = e.d == 0;
            if (fw && red(true, r) && (seed || !red(true, l)))
                || (bw && red(false, l) && (seed || !red(false, r)))
            {
                assert!(e.cost < INF);
                let end = w.edges.get(j + 1).map_or(w.labels.len(), |a| a.start);
                for &y in &w.labels[e.start..end] {
                    let i = self.local[y - self.start];
                    if i != NIL {
                        desk.no_arc(&self.stage.pre, self.col, i, e.d);
                    } else if desk.outsiders.insert(y) {
                        let k = Bv::new(self.l.symbol_w, y).app(&self.l.key);
                        desk.out.prior(k, self.l.base, Pred::Sym);
                    }
                }
            }
        }
    }
}

impl Desk<'_, '_> {
    pub(super) fn flow_cut(&mut self, stage: &Stage, roots: BTreeMap<Col, Vec<(X, Gap)>>) {
        let l = self.l;
        let ids: Vec<_> = l.symbol.iter().map(Bv::to_usize).collect();
        if roots.is_empty() {
            return;
        }
        let sp = adjacency().spine.iter().position(|r| r.contains(&ids[0])).unwrap();
        let range = &adjacency().spine[sp];
        let start = range.start;
        let mut local = vec![NIL; range.len()];
        for (i, &y) in ids.iter().enumerate() {
            local[y - start] = i;
        }
        let mut w = Scratch::default();
        for (col, targets) in roots {
            let z = col.map_or(6, |x| l.z[x]);
            let g = Topology::get(sp, z < 6);
            let p = Problem {
                l,
                stage,
                start,
                col,
                slot: z % 6,
                g,
                targets: &targets,
                local: &local,
                ids: &ids,
            };
            p.prepare(&mut w);
            p.solve(&mut w);
            p.emit(&w, self);
        }
    }
}
