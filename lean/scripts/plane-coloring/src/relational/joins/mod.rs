//! Join planner for the fixed finite checks in this project, especially Band.
//!
//! Untrusted certificate-generation helper for `ra`. Not part of the proof
//! kernel or of the theorem's mathematical assumptions. This tool targets
//! those specific instances; no guarantees of success or efficiency (joins
//! can in principle blow up like a Cartesian product).
//!
//! Use a single thread. Term indices are relative to a thread-local arena.

pub mod factor;

use crate::relational_algebra::{Bv, Column, Tm};
use std::{
    collections::{BTreeMap, BTreeSet},
    error, fmt,
};

/// An unsatisfiability query.
///
/// The goal is to exclude a joint assignment satisfying:
/// * all hypotheses in `pos`, and
/// * each `rule` (if guard then effect).
///
/// `key` does not contribute to this semantics, only to [`Prepared::support`].
#[derive(Clone, Debug, Default)]
pub struct Query {
    /// Prefer a conjunction (or several entries) over more nested boolean structure.
    pub pos: Vec<Tm>,
    /// Rules in tie-break preference order.
    pub rules: Vec<Rule>,
    pub cfg: Config,
}

/// Guarded constraint.
#[derive(Clone, Copy, Debug)]
pub struct Rule {
    /// Boolean. For positive-join rules: when can we establish the effect?
    pub guard: Tm,
    /// Any BV-valued expression identifying the support cost in this rule.
    pub key: Tm,
    /// Boolean. Same syntax recommendations as `pos` if positive-join.
    pub effect: Tm,
}

impl Rule {
    pub fn hyp(self) -> Tm {
        self.guard.not().or(self.effect)
    }
}

impl Query {
    /// Order and syntax in the target theorem.
    pub fn hyps(&self) -> Vec<Tm> {
        self.pos.iter().copied().chain(self.rules.iter().map(|r| r.hyp())).collect()
    }
}

/// Planning preferences. Use `Config::default()` as a starting point.
#[derive(Clone, Debug)]
#[non_exhaustive]
pub struct Config {
    /// Action hints, in priority order. A hint can be skipped if not
    /// currently applicable. After exhausting applicable hints, the planner
    /// picks its own actions (without activating rules you did not designate).
    ///
    /// Before trying a hint, the planner can propagate deterministic
    /// consequences. E.g., if guard+key+effect all known, it can exclude
    /// rows using a rule as a simple filter, even without activation.
    pub hints: Vec<Hint>,

    /// Fail if any individual scan or join result exceeds this many rows.
    /// Not a hard memory limit.
    pub max_rows: usize,

    /// Heuristic for checking many predicates. Used by [Query::prove].

    /// Preference for applying rules as filters when they become
    /// available simultaneously (default 0; lower first, stable).
    pub order: BTreeMap<usize, i32>,

    /// Rule templates, indexed by rule number.
    /// Such rules must not be the subject of `Activate` hints.
    pub dynamic: BTreeMap<usize, Dynamic>,

    /// Treat these rules as paid up front. Requires zero-width key;
    /// support will always demand the unit value, even on empty input.
    /// Not for dynamic rules.
    ///
    /// Useful for guarded facts: the hypothesis can be used in positive
    /// theory, automatically giving us the effect whenever guard becomes
    /// true. `Activate` on a free rule means hint to split on its guard,
    /// to enable this reasoning before the effect is pinned.
    pub free: BTreeSet<usize>,
}

impl Default for Config {
    fn default() -> Self {
        Self {
            hints: vec![],
            order: BTreeMap::new(),
            dynamic: BTreeMap::new(),
            free: BTreeSet::new(),
            max_rows: 10_000_000,
        }
    }
}

#[derive(Clone, Copy, Debug)]
#[non_exhaustive]
pub enum Hint {
    /// Scan and join in this term, if bounded (by an explicit constraint
    /// or simply its width) but not yet pinned. Especially effective for row
    /// indices whose payload columns determine many other terms.
    Scan(Tm),

    /// Designate a positive-join rule. Once guard and key are pinned,
    /// invoke the rule (cost: demand the key for *each* current row passing
    /// guard). Then can treat effect like an additional positive constraint;
    /// for instance, a membership here can unlock new join sources.
    /// Useful when key is relatively cheap or high-value.
    ///
    /// Note: splitting the plan on independent guards can be exponential.
    Activate(usize),

    /// Split the plan on a boolean once pinned (e.g. simplify a mux).
    Split(Tm),

    /// Modify the next non-`If` hint: only try it if all attached `If`
    /// conditions are true by equational theory (using pos and active
    /// branch assumptions).
    If(Tm),
}

#[derive(Debug)]
#[non_exhaustive]
pub enum Error {
    Model(BTreeMap<Tm, Bv>),
    Other(String),
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Error::Model(m) => {
                write!(f, "query has a model")?;
                for (&t, v) in m {
                    write!(f, "; {:?} = {v:?}", t.node())?;
                }
                Ok(())
            }
            Error::Other(s) => write!(f, "{s}"),
        }
    }
}
impl error::Error for Error {}

/// Reusable for batches. See [`Query::prepare`].
pub struct Prepared {
    runner: run::Runner,
}

impl Query {
    /// Prepare for one or multiple [`Prepared::support`] invocations, each
    /// additionally restricting `seed` to a supplied list.
    pub fn prepare(&self, seed: Tm) -> Prepared {
        Prepared { runner: run::Runner::new(self.clone(), seed) }
    }
}

impl Prepared {
    /// Find a sufficient set of keys per rule.
    ///
    /// For every assignment satisfying all `pos` hypotheses, with `seed`
    /// value occurring in `seeds`, some rule has true guard, false effect,
    /// and a demanded key (present in its returned column).
    ///
    /// Results may repeat keys and include redundant fields.
    pub fn support(&mut self, seeds: &Column) -> Result<Vec<Column>, Error> {
        self.runner.support(seeds, false)
    }
}
mod dynamic;
pub use dynamic::{Choices, Dynamic, Test};
mod cone;
mod theory;
pub use theory::saturate;
mod run;
mod search;

pub mod cover;
pub mod frame;
mod prove;
pub mod quick;
