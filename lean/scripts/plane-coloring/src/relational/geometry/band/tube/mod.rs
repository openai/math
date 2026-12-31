//! Scope propagation for a fixed Band instance.
//!
//!
//! ## Algorithm
//!
//! Apply to a **square** with a full cycle of active bars; along each bar,
//! joint constraints `J` being necessary on every orientation. Given
//! conditions on its corners (ports), consider the **word** seen by
//! taking readings at all four corners simultaneously at a variable
//! angle. One symbol, a **shot**, consists of the zone and all four pipes.
//! (Zones are the 6-shift cells given the two pinned axes.) A shot
//! projects to rays on every bar.
//!
//! * First, compute raw shots based on lane alphabets.
//! * Then, for each **port pair** on a bar, filter shots by `H` on both
//!   vertices on both of their incident bars, and by `J` on this bar.
//!   The remaining shots must witness each zone, and each compulsory mark
//!   on both vertices. Otherwise reject this pair.
//! * Optional beam search. Enumerate **beams**, full assignments of four
//!   ports that project to surviving pairs. Take the intersection of the
//!   four shot sets and check zone and marker witnesses as above.
//!   Further optional shot elimination in `ac`.
//! * Vote back via the square module.
//! * After beam search we can also try a form of **hearing** (see `hearing`).
//!   The latter again targets `H,J` entries, this time using shots.
//!
//! ## Commands
//!
//! `S[:mode[:where[:budget[:hearing]]]]`
//!
//! * mode `p` default through port-pair stage only; `b` also beams; `c`
//!   additionally ac within beam; `n` just one pass of ac needs. Prefix mode with `+` (e.g. `S:+b`) to
//!   include the root pair blocker: a shot and the already pinned
//!   perpendicular must project to a possible pair of rays on each bar.
//! * where `pay` default if some corner payspair, `tt` paying with both
//!   neighbors T, `other` paying but not tt, `all`, or a single square id.
//! * budget (default 100000): cycle cap, also cap 10× on two-step paths,
//!   and modes c or n: cap 100× on input shots to ac. All per square. Fall
//!   back to mode p for that square if exceeded.
//! * Alternatively mode `d` (or `+d`) weakens `b` by a diagonal cut:
//!   cap counts two-step paths on both sides, not cycles.
//! * hearing `0` turns off. (Automatic off if no beams; even an interrupted
//!   search on one square related to the anchor can inhibit hearing.)
//!
//! Should typically follow up with local propagation.
//!
//! Stats vector:
//! * jobs, raw shots, duo entries tested, duo successes
//! * cycles, beams, beam input shot count
//! * AC exit losses, 0, AC witness losses
//! * beam successes, their output shots, budget-skipped jobs
//! * one/two ban counts, hearing loss count
//!
//! In mode d, “cycles” counts side paths, “beams” counts triples tested,
//! “beam successes” counts triples surviving on matched diagonals,
//! and beam shot counts are omitted (zero).

use super::*;
use square::{QScene, Sidecar};
use std::path::Path;

const AC_LIMIT: I = 256;

/// corner-domain indices, atlas order
type Beam = [I; 4];
/// cyc→atlas corner order
const C: [I; 4] = [0, 1, 3, 2];

fn succ(i: I) -> I {
    (i + 1) % 4
}
/// beam endpoints of i-th bar cyclically
fn ends(i: I) -> [I; 2] {
    [C[i], C[succ(i)]]
}

fn zone(k: I) -> Zone {
    Zone { layer: k / 6, slot: k % 6 }
}

/// Coverage requests for a fixed beam (or partial beam)
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Need {
    Cell(I),    // zone index 0..layers*6
    Mark(I, I), // corner id, index into node's marks
}

#[derive(Default)]
struct Stats([u64; 16]);
impl Stats {
    fn inc(&mut self, slot: I, n: I) {
        self.0[slot] += n as u64;
    }
}

mod snapshot;
use snapshot::*;
mod masks;
mod pins;
use masks::Shot;
use masks::*;
mod arc_consistency;
mod beams;
mod hearing;
mod solve;
pub use solve::TubeData;

use solve::{Job, Phase};
mod keys;
use keys::*;
mod bridge;
mod inner;
mod outer;
mod raw;
mod resolution;
