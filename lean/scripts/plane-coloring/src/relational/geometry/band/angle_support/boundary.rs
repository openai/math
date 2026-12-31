//! Restrict angular Sym challenges to solver-input symbols.
//!
//! Each task gives a job (and its context, input symbols, and lowest
//! stamp) plus some selectors, e.g. "the symbol gives this note at
//! endpoint 0". We only need *completeness*: if the selector holds of
//! a genuine symbol in that context, it is among the inputs. Not all
//! inputs need be possible.
//!
//! In the compact pack we supply a whitelist (WL) Claim for each kind
//! of selector, with the table of tasks. Citing it permits a positive
//! join: demanded selector & match ⇒ WL.contains(symbol). This is
//! convenient when a challenge gives a witness constrained to satisfy
//! the selector. The WL contains the matching inputs.
//!
//! For E Mark selectors we bypass this mechanism in favor of
//! `back/match_mark.rs`.
//!
//! Two flavors:
//! * N (node). Inputs: all pipes of the type. Share WL across contexts
//!   of that type. Proof by projecting to N.SymOK (static).
//! * E (edge). Project to E.SymStatic (symbol in bounds and matches
//!   spine of context). There can still be deficits: matching symbols
//!   outside the inputs that pass this static test! They must have
//!   already been ruled out by some other reason. Use a second claim
//!   with these exclusions, justified via default hooks before the
//!   angular job's stamp range.
//!
//! During retrograde slicing in the full pack we only need to demand
//! those exclusions (so nothing for N), besides other dependencies
//! not handled here. We can work from the tasks for demanded angular
//! jobs. Compact pass uses tasks regenerated later.
//!
//! As elsewhere, this is all untrusted, generating proof requests
//! to be checked in Lean. For this proof's finite checks specifically.

use super::{Guide, Stamp};
use crate::band_claims::{Atom, Claim, Pack, Session};
use crate::relational_algebra::{Bv, Column, Program, Table, Tm};
use crate::relational_rules::Instance;

/// Candidate restriction.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Sel<V> {
    /// Mark (Demand)
    Mark(V),
    /// Endpoint, pipe Q, zone
    Note(V, V, V),
    /// Side bit, Four Tones, Cells
    Side(V, V, V),
}

pub(super) struct Task {
    pub job: u32,
    pub key: Bv,
    pub base: Stamp,
    /// Unsorted input symbols. Ignored for node in full pack only.
    pub inputs: Column,
    /// Selectors (distinct)
    pub sels: Vec<Sel<Bv>>,
}

mod deficits;
mod matching;
mod whitelist;

#[derive(Clone)]
pub(super) struct FullHandle(Option<std::rc::Rc<deficits::BackwardPass>>);

pub(super) fn register_full(pack: &mut Pack, i: &Instance, prefix: &str) -> FullHandle {
    FullHandle(match prefix {
        "N" => None,
        "E" => Some(deficits::register_full(pack, i, Adapter::new(i, prefix)).into()),
        _ => panic!("unsupported prefix {prefix}"),
    })
}

impl FullHandle {
    pub fn demand(&self, tasks: Vec<Task>) -> Vec<(String, Column)> {
        if let Some(d) = &self.0 { vec![d.demand(tasks)] } else { vec![] }
    }
}

#[derive(Clone)]
pub(super) struct Handle {
    a: Adapter,
    service: [whitelist::Service; 3],
    deficits: Option<deficits::Deficit>,
}

pub(super) fn register(pack: &mut Pack, i: &Instance, prefix: &str, tasks: Vec<Task>) -> Handle {
    let a = Adapter::new(i, prefix);
    let d = match prefix {
        "N" => None,
        "E" => Some(deficits::register(pack, a)),
        _ => unreachable!(),
    };
    let guide = (!a.node && i.schema.rules.contains_key("E.raw")).then(|| Guide::new(i));
    let service = whitelist::register(pack, a, d, guide, tasks);
    Handle { a, service, deficits: d }
}

impl Handle {
    /// Caller: help the planner pin job, context and selector and
    /// derive the match predicate before these activation/scan hints.
    pub fn cite(&self, s: &mut Session, atom: Atom, job: Tm, sel: Sel<Tm>) {
        self.service[sel.kind() as usize].cite(s, self.a, atom, job, sel)
    }

    /// Edge: without positive whitelist. Invoke static facts and
    /// try any previously requested explicit deficit exclusions.
    pub fn direct(&self, s: &mut Session, a: Atom) {
        s.project(a, self.a.projection);
        self.deficits.unwrap().cite(s, a, self.a);
    }
}

use matching::{Adapter, Kind};
