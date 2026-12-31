//! Factored negative checks, optionally with dynamic choices.
//!
//! For example, suppose we know the assignment cannot coincide with
//! *any* of a set of forbidden rows. We can build a rule choosing a row
//! by lookup and testing exclusion at that row. But we need not prove
//! correctness of any particular strategy to choose the row! We might
//! as well tabulate choices on frames the proof uses.
//!
//! Dynamic mode lets the prover augment its hypotheses with instances of
//! such a test. It reports these choices to the caller, who must ultimately
//! prove all hypotheses. E.g. the Band claim certificate generator can add
//! the new choices to its list of actual citations.

use crate::joins::{Hint, Query};
use crate::relational_algebra::{Node, Tm};

/// A rule that can be factored as
/// ```text
///   k = choose(inputs)
///   rule.key = k
///   rule.hyp() = test(inputs, k)
/// ```
/// syntactically by substitution. Variable numbers 0-based.
///
/// Support applies this rule when the inputs are pinned. Only these
/// inputs are exposed to equational theory. This can keep rule-internal
/// terms such as choice lookup out of generated checks.
///
/// In [Query::prove_dynamic], may use other choices k
/// (expressions in variables of the query) and need to assume the test
/// at such choices. In ordinary [Query::prove], this just affects planning.
#[derive(Clone, Debug)]
pub struct Dynamic {
    pub inputs: Vec<Tm>,
    pub choose: Tm,
    pub test: Tm,
}

/// (Rule index, choice) instances.
pub type Choices = Vec<(usize, Tm)>;

fn id(t: Tm) -> usize {
    let Node::Var(_, i) = t.node() else { unreachable!() };
    i
}

impl Dynamic {
    pub fn key(&self, inputs: &[Tm]) -> Tm {
        assert_eq!(inputs.len(), self.inputs.len());
        self.choose.subst(|x| inputs[id(x)])
    }

    /// Test at indicated inputs and key.
    pub fn apply(&self, inputs: &[Tm], key: Tm) -> Tm {
        assert_eq!(inputs.len(), self.inputs.len());
        assert_eq!(key.w(), self.choose.w());
        self.test.subst(|x| if id(x) == inputs.len() { key } else { inputs[id(x)] })
    }

    pub fn hypothesis(&self, key: Tm) -> Tm {
        self.apply(&self.inputs, key)
    }

    /// (Predicate, key) at indicated inputs, with computed choice.
    pub fn computed(&self, inputs: &[Tm]) -> (Tm, Tm) {
        let k = self.key(inputs);
        (self.apply(inputs, k), k)
    }
}

/// A plain predicate (known true at cursor), or dynamic rule at inputs.
#[derive(Clone, Debug)]
pub enum Test {
    Plain(Tm),
    /// Supplied inputs (terms in columns) agree with rule inputs at cursor.
    Dynamic(usize, Vec<Tm>),
}

impl Test {
    pub fn predicate(&self, q: &Query) -> Tm {
        match self {
            Test::Plain(t) => *t,
            Test::Dynamic(i, args) => q.cfg.dynamic[i].computed(args).0,
        }
    }
}

impl Query {
    pub fn static_hyps(&self) -> Vec<Tm> {
        self.pos
            .iter()
            .copied()
            .chain(
                self.rules
                    .iter()
                    .enumerate()
                    .filter(|(i, _)| !self.cfg.dynamic.contains_key(i))
                    .map(|(_, r)| r.hyp()),
            )
            .collect()
    }
    pub(crate) fn validate_dynamic(&self) {
        for (&i, d) in &self.cfg.dynamic {
            let r = self.rules[i];
            assert_eq!(d.computed(&d.inputs), (r.hyp(), r.key), "dynamic rule {i}");
        }
        for h in &self.cfg.hints {
            if let Hint::Activate(i) = h {
                assert!(!self.cfg.dynamic.contains_key(i));
            }
        }
    }
}
