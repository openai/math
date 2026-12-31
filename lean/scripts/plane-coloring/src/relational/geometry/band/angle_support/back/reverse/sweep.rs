//! Joint sweep.
//!
//! Reverse search after a Joint stage. Anchor column fixed. Each
//! demanded pair loss can fail a left or right extension challenge:
//! any actual joint arc gives its anchor legs and adjacent pair AND a forward-
//! reachable source and backward-reachable destination.
//!
//! To rule out reachability we present cuts: some states cut forward
//! (claimed forward unreachable), some cut backward. Need exclude
//!   * arcs challenged but with neither requisite endpoint cut,
//!   * seam (seed) arcs whose right endpoint is cut forward,
//!   * interior arcs whose right but not left endpoint is cut forward,
//!   * likewise backward.
//!
//! Here we search for cheap cuts (reuse across targets, low boundary,
//! few partial layers, avoid costly demands on other column cuts).
//! Restrict to a static adjacency graph; includes outsider rays which
//! the job can exclude via prior symbol losses.
//!
//! As elsewhere, untrusted proof search for these particular finite
//! instances. We do not need optimality, nor completeness/correctness
//! of cut generation: actual claims still need proving.

use super::*;
use crate::geometry::band::angle_support::joint as walk;
use compact::joint::adjacency;
use network::{HI, INF, LO, Network};

/// State layer (≈ open interval between seam/slot boundaries).
/// 2 * zone cell + low bit from walk, so forward order is cyclic.
/// After fixing anchor slot s:
///   gap cell = (zone cell + low bit − s) mod 6.
/// If anchor is an endpoint, only even layers occur.
type Layer = usize;
type State = usize;
/// Ray index within spine.
type Y = usize;
/// Phase comparison (of first ray of arc with anchor); PRE/EQ/POST.
type Phase = usize;

mod map;
use map::{Map, Move};
mod price;
use price::*;
mod cut;
use cut::*;

/// Joint stage.
struct Board<'a> {
    l: &'a Local<'a>,
    stage: &'a Stage,
    map: &'static Map,
    y: Vec<Y>,
    /// job symbol or usize::MAX
    local: Vec<X>,
    fees: Fees<'a>,
}

/// Column of challenges.
struct ColumnCut<'a> {
    b: &'a Board<'a>,
    x: X,
    slot: usize,
    end: bool,
    first: Layer,
    /// Solver flood bits on static state numbers. Help restrict cuts.
    reach: &'a [[bool; 2]],
}
impl ColumnCut<'_> {
    /// Ordinary gap of first ray of an arc, given slot & phase.
    fn gap(&self, s: usize, k: Phase) -> Gap {
        gap(self.slot, s, 2 - k)
    }

    /// Is an allowed step crossing the seam (d=0)?
    fn seam(&self, u: State, v: State) -> bool {
        let m = self.b.map;
        m.layer(v) == self.first && m.layer(u) != self.first
    }

    /// Sequence of layers.
    fn layers(&self) -> impl Iterator<Item = Layer> + Clone + use<> {
        let first = self.first;
        (0..12).step_by(if self.end { 2 } else { 1 }).map(move |j| (first + j) % 12)
    }
}

impl Desk<'_, '_> {
    pub(super) fn joint(&mut self, stage: &Stage, deletes: Deletes) {
        let l = self.l;
        let sp =
            adjacency().spine.iter().position(|r| r.contains(&l.symbol[0].to_usize())).unwrap();
        let map = Map::get(sp, l);
        let y: Vec<_> = l.symbol.iter().map(|v| v.to_usize() - map.start).collect();

        let (rel, idx) = stage.pre.pin();
        let mut local = vec![usize::MAX; map.ray.len()];
        let mut rays = vec![];
        for (i, &y) in y.iter().enumerate() {
            local[y] = i;
            if idx[i] != usize::MAX {
                assert_eq!(idx[i], rays.len());
                rays.push(map.ray[y]);
            }
        }

        let graph = walk::Graph::new(map.t, &rays, rel);
        let mut states = vec![None; graph.ids.len()];
        for (code, &i) in &graph.ids {
            states[i] = map.ids.get(code).copied();
        }
        let mut reach = vec![[false; 2]; map.states()];

        let fees = Fees::new(self.history, stage);
        let b = Board { l, stage, map, y, local, fees };
        let mut solver = Cutter::default();

        for group in deletes.pair.chunk_by(|p, q| idx[p.0] / B == idx[q.0] / B) {
            let j = idx[group[0].0] / B;
            let flood = graph.flood(j, &rel.batch[j]);
            for targets in group.chunk_by(|p, q| p.0 == q.0) {
                let x = targets[0].0;
                let bit = idx[x] % B;
                for (i, &id) in states.iter().enumerate() {
                    if let Some(v) = id {
                        for b in 0..2 {
                            reach[2 * v + b] =
                                [flood.f[2 * i + b].get(bit), flood.b[2 * i + b].get(bit)];
                        }
                    }
                }
                let z = l.z[x];
                let slot = z % 6;
                let end = z >= 6;
                let first = if end { 2 * slot } else { (2 * slot + 11) % 12 };
                let c = ColumnCut { b: &b, x, slot, end, first, reach: &reach };
                solver.solve(&c, self, targets);
            }
        }
    }
}
