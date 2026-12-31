//! Selection of proof compiler outputs.
use super::*;
mod render;
use std::{collections::BTreeSet, path::PathBuf};

/// Select roots to expose to client Lean proofs.
///
#[derive(Default, Clone)]
pub struct Roots {
    terms: BTreeSet<Tm>,
    tables: BTreeSet<Table>,
    thms: BTreeSet<Thm>,
}

#[non_exhaustive]
#[derive(Clone, Debug)]
pub struct ExportConfig {
    pub directory: PathBuf,
    pub backend: BackendConfig,
    /// Try kernel-decodable compression of literal data payloads.
    /// Similar weight as backend.compress; 0 (default) disables it.
    pub data_compress: usize,
}
impl ExportConfig {
    pub fn new(directory: impl Into<PathBuf>) -> Self {
        Self { directory: directory.into(), backend: BackendConfig::default(), data_compress: 0 }
    }
}

impl Thm {
    pub fn id(self) -> usize {
        self.0 as usize
    }
}

impl Roots {
    pub fn term(&mut self, t: Tm) {
        self.terms.insert(t);
    }
    pub fn table(&mut self, t: Table) {
        self.tables.insert(t);
    }
    pub fn theorem(&mut self, t: Thm) {
        self.thms.insert(t);
    }

    /// Lower the selected roots to SIMD jobs and emit their certificate.
    pub fn write(&self, cfg: &ExportConfig) -> std::io::Result<()> {
        self.compile(Some(&Default::default())).write(cfg)
    }
}

mod sink;
use sink::Sink;
mod catalog;
mod data;
use catalog::Layout;
mod columns;
mod package;
mod scalar;

mod payload;
use payload::Payload;

use col::{BackendConfig, Col, Cost, Goal};
mod charges;
mod lower;
pub mod partition;

/// A lowered proof DAG. At bottom are backend goals to prove by SIMD.
/// The optimizer produces proofs from backend goals to the original goals
/// resulting from unary checks (+ sortedness).
pub struct Compiled {
    roots: Roots,
    // Scalar DAG
    terms: Vec<Tm>,
    tables: Vec<Table>,
    pfs: Vec<Pf>,
    thms: Vec<Thm>,
    // Bridges
    bridges: Vec<(Tm, usize)>, // unary term, n
    checks: Vec<Thm>,
    sorted: Vec<Table>,
    unfolds: Vec<Table>,
    // Column DAG
    cols: Vec<Col>,
    proofs: Vec<col::Proof>,
    goals: Vec<(Goal, col::Proof)>,
    backend: Vec<Goal>,
}
