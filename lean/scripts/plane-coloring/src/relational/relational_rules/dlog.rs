//! Derive Horn consequences for the sixfold cut.

use super::*;

#[derive(Clone, Debug)]
pub struct Forward {
    pub widths: Vec<usize>,
    pub premises: Vec<Premise>,
    pub concl: Atom,
}

#[derive(Clone, Debug)]
pub struct Atom {
    pub pred: String,
    pub key: Tm,
}

#[derive(Clone, Debug)]
pub enum Premise {
    Scalar(Tm),
    Atom(Atom),
}

impl Parser<'_> {
    pub(super) fn forward(&mut self, t: &[Tm], schema: &Schema) -> Forward {
        let widths: Vec<_> = (0..self.num()).map(|_| self.num()).collect();
        let mut checks = vec![];
        let count = self.num();
        let mut read = || match self.word() {
            "scalar" => {
                let term = t[self.num()];
                checks.push((term, 1));
                Premise::Scalar(term)
            }
            "atom" => {
                let pred = self.string();
                let key = t[self.num()];
                checks.push((key, schema.w(&pred)));
                Premise::Atom(Atom { pred, key })
            }
            _ => panic!("bad forward premise"),
        };
        let premises = (0..count).map(|_| read()).collect();
        let Premise::Atom(concl) = read() else { panic!("expected atom") };
        check(&[Tm::var(widths.iter().sum(), 0)], &checks);
        Forward { widths, premises, concl }
    }
}

/// Log inferred facts: per step supply a forward rule name and
/// arguments; its premises should hold (atoms from earlier steps).
/// Processing deferred until the end. Duplicate conclusions fine,
/// first derivation selected.
pub struct Log {
    inst: Instance,
    steps: usize,
    logs: BTreeMap<String, Rows>,
}

#[derive(Clone, Debug)]
struct Rows {
    order: Vec<usize>,
    args: Column,
}

impl Log {
    pub fn new(inst: &Instance) -> Self {
        let logs = inst
            .forwards
            .iter()
            .map(|(name, f)| {
                (name.clone(), Rows { order: vec![], args: Column::new(f.widths.iter().sum()) })
            })
            .collect();
        Self { inst: inst.clone(), steps: 0, logs }
    }

    pub fn instance(&self) -> &Instance {
        &self.inst
    }
    pub fn steps(&self) -> usize {
        self.steps
    }

    /// Packed, first argument low.
    #[track_caller]
    pub fn push(&mut self, rule: &str, args: Bv) {
        let Some(rows) = self.logs.get_mut(rule) else { panic!("unknown rule {rule}") };
        assert_eq!(rows.args.w(), args.w(), "width mismatch {rule}");
        rows.order.push(self.steps);
        rows.args.push(&args);
        self.steps += 1;
    }
}

use crate::relational_algebra::{Program, Roots, Thm, bits};

mod emit;
mod process;
