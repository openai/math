//! Pricing possible step/challenge violations.
//!
//! After seam / static adjacency geometry, possible arc y,z
//! additionally needs both anchor legs and the dyad z→y. Absence
//! from the job's pre-state usually gives many possible blockers.
//! Here assign at most one, with a heuristic cost, considering:
//! - static leg mismatch;
//! - prior root blocker on the adjacency (shared);
//! - prior symbol (outsider), or symbol death;
//! - pair deaths (prefer input losses over new work).
//!
//! The cut solver uses additive costs -- repeated blockers therefore
//! can be overcharged.

use super::*;

const ROOT: u16 = 0;
const OUTSIDE: u16 = 4;
const INPUT: u16 = 18;
const ADJ: u16 = 100;
/// Above all finite charges here.
const HARD: u16 = u16::MAX;

/// Unit prices at current stage.
pub(super) struct Fees<'a> {
    /// stages prefix, last=current
    stages: &'a [Stage],
    /// stage of PairInput
    init: usize,
    /// symbol death stage (last index if not known); fee
    death: Vec<(usize, u16)>,
    /// heuristic per-arc pair fee by stage
    pair: Vec<u16>,
}

impl<'a> Fees<'a> {
    pub fn new(h: &'a History, stage: &Stage) -> Self {
        let stages = &h.stages[..h.stages.partition_point(|s| s.rank <= stage.rank)];
        let last = stages.len() - 1;
        let init = stages.iter().position(|s| matches!(s.action, Action::PairInput)).unwrap();
        let mut pair = vec![];
        let mut late = false;
        for s in stages {
            let fee = match s.action {
                Action::PairInput => INPUT,
                Action::Serial => {
                    if late {
                        90
                    } else {
                        50
                    }
                }
                Action::Meet => {
                    if late {
                        320
                    } else {
                        160
                    }
                }
                Action::Joint => {
                    late = true;
                    300
                }
                _ => {
                    if late {
                        120
                    } else {
                        70
                    }
                }
            };
            pair.push(fee);
        }

        let first_joint = stages.iter().position(|s| matches!(s.action, Action::Joint)).unwrap();
        let death = stage
            .pre
            .live
            .iter()
            .enumerate()
            .map(|(x, &live)| {
                if live {
                    return (last, HARD);
                }
                let i = stages.partition_point(|s| s.pre.live[x]) - 1;
                let fee = if i < init {
                    12
                } else if i < first_joint {
                    42
                } else {
                    140
                };
                (i, fee)
            })
            .collect();
        Fees { stages, init, death, pair }
    }

    /// First pair loss strictly before either symbol loss.
    /// For cost and candidate blocker; require gap valid.
    fn loss(&self, x: X, y: X, k: Phase) -> Option<u16> {
        let stop = self.death[x].0.min(self.death[y].0);
        if stop <= self.init {
            return None;
        }
        // Pair input through stop. Both symbols live here.
        let active = |s: &Stage| {
            let (rel, i) = s.pre.pin();
            rel.get(i[y], i[x], k)
        };
        if active(&self.stages[stop]) {
            return None;
        }
        let first = self.init + 1;
        if !active(&self.stages[first]) {
            return Some(self.pair[self.init]);
        }
        let i = first + self.stages[first..stop].partition_point(active) - 1;
        Some(self.pair[i])
    }
}

/// Leg (k,y) status cached once per column.
#[derive(Clone, Copy)]
enum Leg {
    New,
    Skip,
    Ok,
    Symbol(u16),
    Pair(u16),
}
impl Leg {
    fn cost(self) -> u16 {
        match self {
            Self::Ok => HARD,
            Self::Symbol(c) | Self::Pair(c) => c,
            _ => unreachable!(),
        }
    }
}

#[derive(Clone, Copy)]
enum Block {
    /// indexed 3*y+k
    ViaLeg(u32),
    Root(u32),
    Adj(u32),
}

/// Cost/blocker service, also records arcs at risk on final cut.
#[derive(Default)]
pub(super) struct Prices {
    legs: Vec<Leg>,
    /// All costed edges with blockers: x→y penalty; through end.
    paid: Vec<(usize, usize, usize)>,
    blockers: Vec<Block>,
}

impl ColumnCut<'_> {
    fn leg(&self, y: Y, k: Phase) -> Leg {
        let m = self.b.map;
        let r = m.ray[y];
        let a = self.b.y[self.x];
        let d = self.gap(r.slot(), k);
        if d == 0 && a != y {
            return Leg::Skip;
        }
        for j in 0..2 {
            if !source().pair[m.t[j]][m.ray[a].q[j]][d].get(r.q[j]) {
                return Leg::Skip;
            }
        }

        let b = self.b.local[y];
        if b == usize::MAX {
            return Leg::Symbol(OUTSIDE);
        }

        let f = &self.b.fees;
        let sym = f.death[b].1;
        if let Some(w) = f.loss(self.x, b, k) {
            if w < sym {
                return Leg::Pair(w);
            }
        }
        if sym == HARD { Leg::Ok } else { Leg::Symbol(sym) }
    }
}

impl Prices {
    pub fn clear(&mut self, m: &Map) {
        self.legs.clear();
        self.legs.resize(3 * m.ray.len(), Leg::New);
        self.paid.clear();
        self.blockers.clear();
    }

    fn leg(&mut self, c: &ColumnCut, y: Y, k: Phase) -> Leg {
        let p = &mut self.legs[3 * y + k];
        if matches!(p, Leg::New) {
            *p = c.leg(y, k);
        }
        *p
    }

    fn offer(&mut self, c: &ColumnCut, i: usize, k: Phase) -> (i64, Option<Block>) {
        let e = c.b.map.edges[i];
        let t = c.b.l.base;
        if e.gone(t) {
            return (0, None);
        }

        let (y, z) = e.rays();
        let left = self.leg(c, y, k);
        if matches!(left, Leg::Skip) {
            return (0, None);
        }
        let right = self.leg(c, z, k);
        if matches!(right, Leg::Skip) {
            return (0, None);
        }
        if e.root(t) {
            return (ROOT.into(), Some(Block::Root(u32::try_from(i).unwrap())));
        }

        let (w, r) = (left.cost(), y).min((right.cost(), z));
        if w > ADJ {
            let a = c.b.local[z];
            let b = c.b.local[y];
            if a != usize::MAX && b != usize::MAX {
                if let Some(v) = c.b.fees.loss(a, b, EQ) {
                    let fee = ADJ + 2 * v;
                    if fee < w {
                        return (fee.into(), Some(Block::Adj(u32::try_from(i).unwrap())));
                    }
                }
            }
        }
        if w == HARD { (INF, None) } else { (w.into(), Some(Block::ViaLeg((3 * r + k) as u32))) }
    }

    pub fn quote(&mut self, c: &ColumnCut, i: usize, k: Phase) -> i64 {
        self.offer(c, i, k).0
    }

    /// Charge step/challenge violation, accumulating candidate
    /// blockers if the network arc x→y is actually cut. `is` in death
    /// order, all for the same phase (can be singleton).
    pub fn charge(
        &mut self,
        n: &mut Network,
        x: usize,
        y: usize,
        c: &ColumnCut,
        is: std::ops::Range<usize>,
        k: Phase,
    ) {
        if x == LO || y == HI || x == y {
            return;
        }
        let start = self.blockers.len();
        let mut total = 0;
        for i in is {
            if c.b.map.edges[i].gone(c.b.l.base) {
                break;
            }
            let (cost, b) = self.offer(c, i, k);
            total += cost;
            if total >= INF {
                self.blockers.truncate(start);
                break;
            }
            if let Some(b) = b {
                self.blockers.push(b);
            }
        }

        n.add(x, y, total);
        if self.blockers.len() != start {
            self.paid.push((x, y, self.blockers.len()));
        }
    }

    /// Demand blockers used on the final cut.
    pub fn emit(&mut self, c: &ColumnCut, n: &Network, d: &mut Desk) {
        let m = c.b.map;
        let mut start = 0;
        let mut via = vec![false; self.legs.len()];
        for &(x, y, end) in &self.paid {
            if n.high(x) && !n.high(y) {
                for &b in &self.blockers[start..end] {
                    match b {
                        Block::ViaLeg(k) => via[k as usize] = true,
                        Block::Root(i) => {
                            let (y, z) = m.edges[i as usize].rays();
                            d.out.root(m.start + z, 10, m.start + y);
                        }
                        Block::Adj(i) => {
                            let (y, z) = m.edges[i as usize].rays();
                            d.wants.insert(Want::Pair(Pair(c.b.local[z], 10, c.b.local[y])));
                        }
                    }
                }
            }
            start = end;
        }

        for (i, &used) in via.iter().enumerate() {
            if !used {
                continue;
            }
            let y = i / 3;
            let b = c.b.local[y];
            match self.legs[i] {
                Leg::Symbol(_) if b == usize::MAX => {
                    let z = m.start + y;
                    if d.outsiders.insert(z) {
                        let l = d.l;
                        d.out.prior(Bv::new(l.symbol_w, z).app(&l.key), l.base, Pred::Sym);
                    }
                }
                Leg::Symbol(_) => {
                    d.wants.insert(Want::Symbol(b));
                }
                Leg::Pair(_) => {
                    d.wants.insert(Want::Pair(Pair(c.x, c.gap(m.ray[y].slot(), i % 3), b)));
                }
                _ => unreachable!(),
            }
        }
    }
}
