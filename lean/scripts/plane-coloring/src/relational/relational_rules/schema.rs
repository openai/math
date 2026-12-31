use super::*;

/// Rules whose hypotheses and conclusions share a term context.
///
/// Rule tuples are packed in order, first field *low*, even when empty.
/// All predicates are unary (one BV key); plays/witnesses also one BV each.
#[derive(Clone, Debug, Default)]
pub struct Schema {
    /// Predicate names to key widths.
    pub preds: BTreeMap<String, usize>,
    /// Rule names to rules.
    pub rules: BTreeMap<String, Rule>,
}

/// If P(k), then any play p admits a witness w supplying the given facts.
/// Terms in k (var 0), p (var 1), w (var 2).
#[derive(Clone, Debug)]
pub struct Rule {
    pub pred: String,
    pub play_w: usize,
    pub wit_w: usize,
    pub facts: Vec<Fact>,
}

/// Guarded atom or scalar.
/// Order: depth first left to right, splitting conjunctions and implications syntactically.
#[derive(Clone, Debug)]
pub struct Fact {
    pub guard: Tm,
    pub what: What,
}

#[derive(Clone, Debug)]
pub enum What {
    Atom { pred: String, key: Tm, decreases: bool },
    Scalar(Tm),
}

#[track_caller]
pub fn check(vars: &[Tm], pairs: &[(Tm, usize)]) {
    for &(t, w) in pairs {
        assert_eq!(t.w(), w);
    }
    for t in Tm::postorder(pairs.iter().map(|p| p.0)) {
        if matches!(t.node(), Node::Var(..)) {
            assert!(vars.contains(&t), "free {:?} not in {vars:?}", t.node());
        }
    }
}

impl Schema {
    /// Width.
    #[track_caller]
    pub fn w(&self, pred: &str) -> usize {
        let Some(&w) = self.preds.get(pred) else { panic!("unknown predicate {pred}") };
        w
    }
    /// Var 0.
    pub fn key(&self, pred: &str) -> Tm {
        Tm::var(self.w(pred), 0)
    }

    #[track_caller]
    pub fn rule(&self, name: &str) -> &Rule {
        let Some(r) = self.rules.get(name) else { panic!("unknown rule {name}") };
        r
    }

    pub fn validate(&self) {
        for Rule { pred, play_w, wit_w, facts } in self.rules.values() {
            let mut pairs = vec![];
            for Fact { guard, what } in facts {
                pairs.push((*guard, 1));
                pairs.push(match what {
                    What::Atom { pred, key, .. } => (*key, self.w(pred)),
                    What::Scalar(t) => (*t, 1),
                });
            }
            check(&[self.key(pred), Tm::var(*play_w, 1), Tm::var(*wit_w, 2)], &pairs);
        }
    }
}
