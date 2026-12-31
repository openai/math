//! Refutations for the compact certificate. Reconstruct trace,
//! resolving clauses to prove misses. Unit of work: one square (all
//! stages). So earlier results can be shared.

use super::*;
use conflict::*;
use conflict::{D, Id, Mask};
use trace::{Base, Trace};

/// A ticket specifies a test passed by the target shot, separately
/// on its zone and each pipe.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Ticket {
    Cell(u8), // Lean zone code
    Mark { u: u8, g: u16, m: u32 },
    Window { axis: u8, gap: u8, corners: [u8; 2], q: [u16; 2] },
    Exit { side: u8, cells: u8, letters: [u8; 4], case: u8 },
}

/// Justifications for initial clauses. AC clauses (Need, Exit)
/// themselves have dependencies among earlier conflicts.
#[derive(Clone)]
pub enum Leaf {
    Domain,
    Ticket,
    Gap,
    Bridge { bar: u32, y: u32, ends: [u8; 2], gate: bool },
    Pair,
    Need { ticket: u32, gap: u8, proof: Id },
    Exit(Box<Escape>),
}

#[derive(Clone)]
pub struct Escape {
    pub first: u32, // tickets first .. first+5
    pub proof: [Id; 5],
}

impl Refs for Leaf {
    fn links(&mut self) -> &mut [Id] {
        match self {
            Self::Need { proof, .. } => std::slice::from_mut(proof),
            Self::Exit(e) => &mut e.proof,
            _ => &mut [],
        }
    }
}

type Solver = Engine<Leaf>;

/// Decode tables, common to all stages.
pub struct Catalog {
    pub square: I,
    pub ports: [Vec<I>; 4],
    pub zones: Vec<I>,
    /// zone, corner → pipe alphabet (Lean Q)
    pub pipes: Vec<[Vec<I>; 4]>,
    pub tickets: Vec<Ticket>,
}

/// Domain restrictions at one stage. Masks are positive.
pub struct Stage {
    pub site: I,
    pub zone: Mask,
    pub one: Vec<[Mask; 4]>,
    /// zone, u, neighbor selector (0 means u xor 1, else u xor 2),
    /// code at that neighbor → possible codes at u
    pub two: Vec<[[Vec<Mask>; 2]; 4]>,
}

pub struct Answer {
    /// Global compact T.Ban row id
    pub row: I,
    pub ticket: u32, // Cell or Mark (Has), or Window (Vote)
    pub proof: Id,
}

pub struct Booklet {
    pub cat: Catalog,
    pub stages: Vec<Stage>,
    pub proof: Vec<Item<Leaf>>, // stage = stages index
    pub answers: Vec<Answer>,
}

mod bars;
mod pair;
mod play;
mod run;
mod space;
mod tests;
pub use run::all;

use pair::Warm;
use space::View;
use tests::Pool;
