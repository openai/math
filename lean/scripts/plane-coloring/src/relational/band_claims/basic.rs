use super::*;

pub(crate) use crate::relational_rules::check;
pub use crate::relational_rules::{Fact, Schema, What};

/// All claims in a common rank induction. A goal is just an unconditional
/// claim (see [Claim::goal]). All names are case sensitive.
#[derive(Clone, Debug)]
pub struct Problem {
    pub schema: Schema,
    pub rank_w: usize,
    pub claims: BTreeMap<String, Claim>,
}

/// For all k,i (variables 0,1):
///
///    P(k) → valid(i) → guard(k,i) → effect(k,i)
///
/// Can be cited if strictly smaller lexicographic (rank(i), priority, μ(k)).
/// Rank width problem-wide (e.g. 24 bits); μ is a hidden semantic measure for
/// certain decreasing atoms; Lean handles it.
///
/// The index i doubles as a demand token. valid may be used to indicate
/// whether an index is in range, so custom-demand handlers never receive
/// invalid tokens. Otherwise set true.
#[derive(Clone, Debug)]
pub struct Claim {
    pub pred: String,
    pub ix_w: usize,
    pub rank: Tm,
    pub priority: u32,
    pub valid: Tm,
    pub guard: Tm,
    pub effect: Tm,
}

impl Claim {
    pub fn goal(pred: impl Into<String>, rank_w: usize) -> Self {
        Claim {
            pred: pred.into(),
            ix_w: 0,
            rank: Tm::ones(rank_w),
            priority: u32::MAX,
            valid: Tm::bool(true),
            guard: Tm::bool(true),
            effect: Tm::bool(false),
        }
    }
    pub fn ix(&self) -> Tm {
        Tm::var(self.ix_w, 1)
    }

    pub fn is_goal(&self) -> bool {
        self.ix_w == 0
            && self.valid == Tm::bool(true)
            && self.guard == Tm::bool(true)
            && self.effect == Tm::bool(false)
    }
}

/// Substitute tuple for variables by number.
pub fn sub(args: &[Tm]) -> impl FnMut(Tm) -> Tm + '_ {
    Tm::subst_fn(move |t| {
        let Node::Var(_, i) = t.node() else { unreachable!() };
        args[i]
    })
}

impl Problem {
    pub fn new(schema: Schema, rank_w: usize) -> Self {
        schema.validate();
        Problem { schema, rank_w, claims: BTreeMap::new() }
    }

    #[track_caller]
    pub fn claim(&self, name: &str) -> &Claim {
        let Some(c) = self.claims.get(name) else { panic!("unknown claim {name}") };
        c
    }
    #[track_caller]
    pub fn add(&mut self, name: &str, claim: Claim) {
        self.check_claim(&claim);
        assert!(self.claims.insert(name.into(), claim).is_none(), "duplicate claim {name}");
    }

    #[track_caller]
    fn check_claim(&self, c: &Claim) {
        check(&[c.ix()], &[(c.rank, self.rank_w), (c.valid, 1)]);
        check(&[self.schema.key(&c.pred), c.ix()], &[(c.guard, 1), (c.effect, 1)]);
    }
}
