//! Column optimizer. Like the rest of this crate, scoped to generating
//! certificates for the fixed finite instances of this project. Untrusted:
//! proofs checked in Lean.
//!
//! Goal is to keep the SIMD proof costs feasible. Slicing, pruning,
//! batching. For example:
//!
//! * A tuple field projected from a lookup: push the bit slice *before*
//!   lookup. Maybe the table itself came from a packed tuple computed by
//!   previous lookups. We can recursively optimize the needed subexpressions,
//!   ignoring other fields, and have a chance to notice e.g. constant and
//!   index fields that don't need a real lookup.
//! * Many resulting lookups? Merge across the whole program. Especially
//!   important since even a few queries can be expensive (large source).
//!   And pack payload fields back together as needed: the slicing gave us
//!   some field-level width analysis for free.
//!
//! Each pass maps roots to equivalent (row-wise `Same`) columns, using
//! an equality justification log. At the end generate the needed proofs
//! based on the log.
//!
//! Simplify slices locally, batch related lookups, and retain a justification that reconstructs
//! the initial goal.
//!
//! Heuristic and specialized; not guaranteed to improve or succeed on
//! arbitrary column programs. Assumes compiler shape limits; use large
//! enough stack for recursive traversals.

use super::{Arg, Bv, Col, Goal, Op, Proof};
use std::collections::HashMap;

// Building lemma arguments (all explicit, no inference at replay).
const OK: Arg = Arg::TrueRefl;
trait AsArg {
    fn arg(self) -> Arg;
}
impl AsArg for Arg {
    fn arg(self) -> Arg {
        self
    }
}
impl AsArg for usize {
    fn arg(self) -> Arg {
        Arg::Nat(self)
    }
}
impl AsArg for Col {
    fn arg(self) -> Arg {
        Arg::Col(self)
    }
}
impl AsArg for Proof {
    fn arg(self) -> Arg {
        Arg::Pr(self)
    }
}
impl AsArg for Bv {
    fn arg(self) -> Arg {
        if let Some(n) = self.as_usize() { Arg::Nat(n) } else { Arg::Large(Box::new(self)) }
    }
}
macro_rules! args {
    ($($x:expr),* $(,)?) => { vec![$($x.arg()),*] };
}
mod explain;
use explain::Equalities;

fn zero(n: usize, w: usize) -> Col {
    Op::Lit(n, Bv::zero(w)).col()
}

// Interning without simplification.
trait Syntax {
    fn litval(self) -> Option<Bv>;
    fn slice(self, s: usize, len: usize) -> Col;
    fn app(self, low: Col) -> Col;
    fn lookup(self, index: Col) -> Col;
}
impl Syntax for Col {
    fn litval(self) -> Option<Bv> {
        if let Op::Lit(_, b) = self.op() { Some(b) } else { None }
    }
    fn slice(self, s: usize, len: usize) -> Col {
        Op::Extract(s, len, self).col()
    }
    fn app(self, low: Col) -> Col {
        Op::App(self, low).col()
    }
    fn lookup(self, index: Col) -> Col {
        Op::Lookup(self, index).col()
    }
}

/// Special gather pattern usable for backend rank fusion.
fn rank_lookup(table: Col, index: Col) -> bool {
    matches!(index.op(),Op::Rank(_,t,_) if t==table)
}

mod batch;
mod simplify;
pub use batch::Batch;

/// DAG passes. Config layout may change.
#[derive(Clone, Debug)]
pub struct Config {
    /// Enable optimizer (which always starts with simplification)
    pub simplify: bool,
    /// Aggressively slice lookups (project fields, prune dead operands).
    /// Can increase number of lookups; intended to precede batching.
    pub slice: bool,
    /// Push extracts through bitwise AND, OR, XOR. Disable to avoid
    /// expression blowup for repeated overlapping shifted slices.
    pub slice_logic: bool,
    /// Group queries and pack payload fields after simplification.
    pub batch: Option<Batch>,
}

impl Default for Config {
    fn default() -> Self {
        Self { simplify: true, slice: true, slice_logic: true, batch: Some(Batch::default()) }
    }
}

/// Produce proofs of the goals; Run steps specify backend goals.
pub fn optimize(goals: &[Goal], cfg: &Config) -> Vec<Proof> {
    if !cfg.simplify {
        return goals.iter().map(|g| g.run()).collect();
    }
    let mut roots: Vec<_> = goals.iter().map(|g| g.col()).collect();
    let mut eq = Equalities::default();
    simplify::run(&mut eq, &mut roots, cfg);
    if let Some(cfg) = &cfg.batch {
        batch::run(&mut eq, &mut roots, cfg);
    }
    eq.finish(goals, &roots)
}
