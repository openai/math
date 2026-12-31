//! Generate certificates for support claims on a band of adjacent squares.
//!
//! Untrusted. The actual proof is checked in Lean. For these specific
//! instances only; no efficiency or completeness guarantees.

use crate::joins::{Config, Hint, Query};
use crate::relational_algebra::{Node, Tm};
use std::collections::BTreeMap;

mod basic;
pub use basic::*;
mod proof;
pub use proof::*;

use crate::relational_algebra::{Bv, Column};
mod pack;
pub use pack::*;
mod retro;
pub use retro::*;

pub mod ledger;
mod memo;
pub use ledger::Ledger;

mod sparse;
pub use sparse::*;

pub mod emit;
