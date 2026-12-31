//! Compile relational derivations into equational proofs.
//!
//!
//! Identifiers belong to a thread-local context. Do **not** use them cross-thread.

use std::{
    cell::RefCell,
    collections::{HashMap, HashSet},
    fmt,
    rc::Rc,
};

/// HashMap with deterministic hasher for reproducibility within same rustc/platform.
pub type DHashMap<K, V> = HashMap<K, V, std::hash::BuildHasherDefault<std::hash::DefaultHasher>>;
pub type DHashSet<K> = HashSet<K, std::hash::BuildHasherDefault<std::hash::DefaultHasher>>;

mod bv;
mod sort;
pub use bv::{Bv, Column};

mod term;
pub use term::{Node, Source, Table, Tm, bits};

mod eval;
pub use eval::external::External;
pub use eval::{Program, forget_all};

pub mod col;
mod proof;
pub use proof::export::{ExportConfig, Roots};
pub use proof::join::{bandjoin, eqjoin, filter};
pub use proof::{Proof, Thm};

pub use eval::decision::Decision;
