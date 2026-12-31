//! Angular sweep solver and certificate generator (untrusted).
//!
//!
//! The angular predicates specify which local assignments each entry covers.
//!
//! The solver is pure: it takes local information about a configuration
//! (one Setup key for a node, link, or larger constellation), and returns
//! tighter information. The caller owns the recording of any outputs used.
//! To certify such a use, the call can be replayed here and its dependencies
//! traced backwards.
//!
//! Conventions:
//! * Pipes in this code use their local IDs (known type separately).
//! * Endpoint nomenclature: center whose pipes we read; View frame. The
//!   endpoint frame sets order within a tune. Ambient frame for gaps!
//! * Catalog IDs are per type, tunes are modulo cyclic rotation.
//! * Dyads/Table direction: `(p,d,q)` where gap d from p to q.
//! * Pinned: Zone layer/slot, Relation as in stock: row x col y, PRE/EQ/POST
//!   if the phase of x compares less/equal/greater than y. 2 or 4 layers,
//!   starting after pin A. Only use d = gap(zx.slot, zy.slot, cmp)
//!   as gap from x to y (the reversal is frequently needed below).
//!
//! The inputs must contain all actual possibilities. A user of a negative
//! result (ban on symbol/pair/etc.) who wants to certify it must be ready
//! to justify, on retrograde demand, the input constraints. Live outputs
//! of this solver are *also* just overapproximations.

use super::*;

mod dict;
pub use self::dict::{AngularData, TuneLib};

pub use joint::Grid;
mod catalog;
pub use self::catalog::{Catalog, Rec, Tune, Ways};

/// External marks. Solver adds blocker obligations, not needed here.
/// Pack up to 64 bits. For each set bit in `all`, Setup has the
/// corresponding mark, compulsory twice if also in `twice`. The caller
/// must have the correspondence available for certification.
#[derive(Clone, Copy)]
pub struct Marks<'a> {
    pub all: u64,
    pub twice: u64,
    /// Mask per input symbol of marks hit.
    pub hit: &'a [u64],
}

/// Pinned sweep endpoint. Enter every endpoint, even if not using a tune
/// track there. Endpoint IDs 0,1,...,count-1 (others unused).
#[derive(Clone, Copy)]
pub struct End<'a> {
    pub t: usize,
    /// Pipe per input symbol.
    pub p: &'a [usize],
    pub rev: bool,
    /// Possible tunes here (catalog IDs, all rotations), sorted unique.
    /// None to ignore (required None for noncrowns).
    pub track: Option<&'a [u32]>,
}

/// Input pinned sweep (Link, Scope).
#[derive(Clone, Copy)]
pub struct Pin<'a> {
    /// Enable the joint adjacent sweep. Requires E-edge context;
    /// raw rays indexed like symbols.
    pub joint: Option<&'a [Ray]>,
    pub n: usize,
    /// Zones indexed by input symbol. Inputs are 0..z.len().
    pub z: &'a [Zone],
    pub ends: &'a [End<'a>],
    pub marks: Marks<'a>,
    pub rounds: usize,
}

pub struct Out {
    /// Surviving symbols (sorted).
    pub old: Vec<usize>,
    /// Relation restricted to survivors. None if rounds zero.
    pub rel: Option<Relation>,
}

/// Input Node sweep. One endpoint, frame aligned with ambient.
/// Symbols all pipes of type t.
#[derive(Clone, Copy)]
pub struct Node<'a> {
    pub t: usize,
    pub pair: &'a Dyads,
    pub marks: Marks<'a>,
    /// Catalog IDs sorted.
    pub tunes: &'a [u32],
}

mod guide;
pub use self::guide::Guide;

mod marks;
mod node_solver;
pub use self::node_solver::node;

mod pinned;
pub use pinned::narrow::narrow;
mod joint;
pub use self::joint::joint_reachability;
pub use self::joint::sig as joint_sig;
pub use self::pinned::pin;
pub use self::pinned::probe as probe_reset;

mod archive;
pub use self::archive::{Archive, Job, Replay, ban, register};
mod back;
mod boundary;
pub use back::{adj_base, adjacency};

fn tone(t: usize, p: usize, side: bool) -> usize {
    let p = pipe(t, p);
    let x = if side { p.r } else { p.l };
    let y = if t < T { x & p.near } else { 0 };
    x & 1 | ((x >> 2 ^ x >> 5) & 1) << 1 | ((x >> 4 ^ y) & 1) << 2 | ((y >> 1 ^ y >> 2) & 1) << 3
}
pub use joint::Blocker;
