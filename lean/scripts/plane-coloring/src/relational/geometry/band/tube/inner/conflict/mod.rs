//! Mask resolution over shot fields.
//!
//! This is a small-domain proof-producing exhaustive search for
//! these finite instances. Do not use for untrusted inputs.
//!
//! Interpret a clause as a taboo. If **all** stated literals hold,
//! the pivot field's code may not be in the indicated mask either.
//! I.e. a plain clause (mask full) prohibits those literals together.
//! The square is implicit and fixed.
//!
//! Unit propagation cache: for each cube and possible pivot, at most
//! one clause/bundle (union masks). A plain clause mentioning the
//! pivot value registers as contributing its singleton. Contexts can
//! be queried with wildcard matching. Any proofs learned may be re-used,
//! also at later stages on this square.
//!
//! Search discipline guarantees completeness against the needed
//! elementary constraints: positive zone masks apply when branching
//! on zone (always first), then positive pipe masks (unary or binary
//! in both directions) and gap masks. Other needed conflicts are
//! plain. Not full propagation: we may ignore negative masked clauses
//! when not branching on their field.
//!
//! The verified certificate doesn't rely on search correctness.

use super::*;

pub type Id = u32;
const NONE: Id = !0;
fn id(n: I) -> Id {
    assert!(n < NONE as I);
    n as Id
}

pub const Z: I = 0;
pub const Q: I = 1;
pub const D: I = 5;
pub const X: I = 6; // z and q of anchor

pub const ANY: u8 = 127;
pub const ANY_P: u16 = 8191;
pub const ANY_T: u32 = (1 << 24) - 1;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Cube {
    pub a: [u8; 11],
    pub p: [u16; 4],
    pub t: u32,
}

pub const BLANK: Cube = Cube { a: [ANY; 11], p: [ANY_P; 4], t: ANY_T };

type Scope = u16;

fn weight(s: Scope) -> u32 {
    s.count_ones() + 4 * (s >> X).count_ones()
}

impl Cube {
    pub fn field(self, i: I) -> u32 {
        match i {
            0..=10 => self.a[i] as u32,
            11..=14 => self.p[i - 11] as u32,
            _ => self.t,
        }
    }

    fn scope(self) -> Scope {
        let s = self
            .p
            .iter()
            .rev()
            .fold((self.t != ANY_T) as Scope, |s, &x| s << 1 | (x != ANY_P) as Scope);
        self.a.iter().rev().fold(s, |s, &x| s << 1 | (x != ANY) as Scope)
    }

    /// Union, assuming compatible.
    pub fn and(self, b: Self) -> Self {
        Self {
            a: from_fn(|i| self.a[i] & b.a[i]),
            p: from_fn(|i| self.p[i] & b.p[i]),
            t: self.t & b.t,
        }
    }

    fn omit(mut self, i: I) -> Self {
        self.a[i] = ANY;
        self
    }
}

pub type Mask = u128;
pub const ALL: Mask = !0;

#[derive(Clone, Copy, Debug)]
pub struct Clause {
    pub cube: Cube,
    pub pivot: I,
    pub mask: Mask,
}

impl Clause {
    pub fn plain(cube: Cube) -> Self {
        Self { cube, pivot: Z, mask: ALL }
    }
    fn for_pivot(self, i: I) -> Mask {
        if self.mask != ALL {
            assert_eq!(self.pivot, i);
            self.mask
        } else {
            match self.cube.a[i] {
                ANY => ALL,
                v => 1 << v,
            }
        }
    }
}

mod db;
mod log;
mod search;
mod slim;
mod trie;

pub use db::Engine;
pub use slim::{Item, Refs, Step};
