//! Backbone for the Band search and certificate generator.
//!
//!
//! For each spine, the lanes support its local configurations. Node updates restrict their
//! domains. If a lane loses its last support, propagate the exclusion to the nodes.
//!
//! We reuse stock data structures (Ray, Relation, Port, ...). Ray indices
//! in a lane's solver state are local & temporary; `ids` turns them into
//! global permanent IDs in the atlas. Ports consist of a node context id
//! and a group element (frame change). Normalize the latter to a coset
//! representative. For contexts see the nodes generator.

use super::*;
use std::path::Path;

/// Minimum transform under left composition by the symmetry subgroup.
pub struct Coset {
    /// Representatives on the given type.
    pub gs: Vec<G>,
    // indexed by group
    map: Vec<u16>,
}

impl Coset {
    pub fn new(t: I, sym: &[G]) -> Self {
        let mut gs = vec![];
        let mut map = vec![0; 1440];
        for &g in &ty(t).sym {
            let h = sym.iter().map(|&s| s.mul(g)).min().unwrap();
            if h == g {
                gs.push(g);
            }
            map[g.0] = short(h.0);
        }
        Self { gs, map }
    }

    pub fn norm(&self, g: G) -> G {
        G(self.map[g.0] as I)
    }
}

/// Online state for one spine.
///
/// When seen by other modules, the available node contexts `v`
/// are those at the current epoch's frontier. Explicit tables use
/// only live v. Dead v banned (Hooks `N.Has`); hence needn't be
/// considered. (Internal nodes from old epochs do not count as dead.)
///
/// Links E.H, E.J, etc. are all values of `Link` in Lean, just with
/// different restrictions. R refers to unconstrained root-root;
/// H one port, other end at root; J two ports.
/// See E.Has E.Sym E.Pair predicates on them.
///
/// `rays`: sorted. Hooks can refute E.Sym(R,y) if absent.
/// `rel` when present: relation on these rays. Hooks refute missing
/// E.Pair(R,x,d,y).
///
/// The rows of `half[r]` are distinct and cover oriented edges with normalized port at side
/// `r`. For each missing valid port, refute `E.Has(H)`. For a missing bit `y`, refute
/// `E.Sym(H,y)`.
///
/// `join` when present: as half, but both normalized endpoints; and if
/// `want` present, further condition on having some wanted occurrence.
/// Equivalently gate pos (else any).
///
/// Extensions using this solver can further restrict the tables (providing
/// their own hooks). After such restriction, call solve op ends; default
/// tidy will update tables. For extension requests:
/// * Remove rows only if Has banned.
/// * Don't remove R rays directly; to deny Sym, remove from half (clear
///   across one whole side).
/// * May leave empty rows. Standard hooks cover further cross-table bans
///   via projections.
///
pub struct LaneX {
    pub id: I,
    pub rays: Vec<Ray>,
    pub ids: Vec<I>,
    pub rel: Option<Relation>,
    pub half: [Vec<(Port, Bits)>; 2],
    pub join: Option<Joined>,
}

impl LaneX {
    pub fn sp(&self) -> Spine {
        book().sp[self.id]
    }
}

/// Only joined after splitting finishes. Wants mask, if any, is in
/// current ray indices.
pub struct Joined {
    pub want: Option<Bits>,
    pub rows: Vec<([Port; 2], Bits)>,
}

impl Bits {
    pub fn count(&self) -> I {
        self.0.iter().map(|x| x.count_ones() as I).sum()
    }
    pub fn any_and(&self, r: &Bits) -> bool {
        self.0.iter().zip(&r.0).any(|(x, y)| x & y != 0)
    }
}

pub struct Net {
    pub nodes: Nodes,
    /// Indexed by node id. Only live entries defined.
    pub cos: Vec<Coset>,
    /// Indexed by spine.
    pub ls: Vec<LaneX>,
    /// Square set, atlas indices (into source().sel).
    pub sq: Vec<I>,
}

/// Extensions may restrict node or lane tables or squares.
pub trait Extension {
    /// Return whether the command in `args[0]` was accepted.
    fn step(&mut self, _n: &mut Net, _clock: &mut Clock, _args: &[&str]) -> bool {
        false
    }
    fn save(&self, _n: &Net, _dir: &Path) {}
}

impl Extension for () {}

dump_impl!(LaneX, id, rays, ids, rel, half, join);
dump_impl!(Joined, want, rows);
dump_impl!(Ray, d, q);
dump_impl!(Relation, n, batch);
dump_impl!(Port, i, g);
dump_impl!(Coset, gs, map);
dump_impl!(Net, nodes, cos, ls, sq);

pub mod forward;
pub use forward::EdgeData;
pub use forward::ports;
pub use forward::rlist;
pub use forward::solve_main;
