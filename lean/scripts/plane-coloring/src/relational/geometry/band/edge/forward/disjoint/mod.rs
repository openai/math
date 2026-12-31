//! Both-vote: disjointness of two ray supports on the terminal port space.
//!
//! Each actual edge has an address on a given end of a given spine,
//! indicating its terminal port. Address intervals cut out subtrees of
//! the gridded port context tree. At an interval certifying passage
//! through a particular port, we can forbid edges by projecting to that
//! port and using prior losses. We assemble intervals by joining in a DAG.

use super::*;

/// Spine end: id = 2*sp + r.
type Side = u8;

/// Constraint on the edge. "Contains this ray", "contains some ray
/// with this side label", or none.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum Sel {
    Any,
    Label(u16, u8), // (local pipe idx, gap) of the ray on this side
    Ray(u32),       // global id
}

/// DAG certificate passed to the compact planner.
/// Each item proves: there is no edge at this side with address
/// in the indicated interval and satisfying both selectors.
/// Join selectors imply both predecessors' selectors, up to permutations.
/// The two intervals must overlap or touch, and their hull must be strictly wider.
/// Terminal items have selectors `[sel, Any]`. The value of `sel` determines
/// which earlier ban to cite through the given port.
///
/// * Any: E.NoPort (Has memo)
/// * Label: N.MemoPair
/// * Ray: E.MemoSym
///
/// DAG item indices are stable and precede uses.
/// Goals: given both exact rays, the target item's selectors apply,
/// denying the full interval.
#[derive(Default)]
struct Dag {
    items: Vec<Item>,
    goals: Vec<Goal>,
}

#[derive(Clone, Copy)]
struct Item {
    stamp: u32,
    side: Side,
    lo: u32,
    hi: u32, // inclusive!
    sel: [Sel; 2],
    how: How,
}

#[derive(Clone, Copy)]
enum How {
    Join(u32, u32),
    Terminal(Port),
}

struct Goal {
    side: Side,
    x: u32,
    y: u32,
    item: u32,
}

pub(super) mod interval;
mod planner;

pub(super) mod opt;
