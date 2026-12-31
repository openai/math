//! Operations for dynamic mode.

use super::*;
use crate::joins::Test;

impl Engine {
    /// Filter by positional tests; like [Engine::retain], with dynamic
    /// rules at inputs known at the cursor.
    pub fn retain_dynamic(&mut self, r: &Rel, tests: &[Test]) -> Step<Rel> {
        let choices = self.choices.as_mut().expect("need dynamic mode");
        let f = r.frame.retain_dynamic(&mut self.proof, &self.q, choices, tests);

        self.rel(f, r.terms.clone())
    }

    /// Filter using selected dynamic rules. Their inputs must be located
    /// (as in [Engine::locate]).
    #[track_caller]
    pub fn filter_dynamic(&mut self, r: &Rel, indices: &[usize]) -> Step<Rel> {
        let cfg = self.q.clone();
        let inputs = |i| &cfg.cfg.dynamic[&i].inputs;

        let terms: Vec<_> = indices.iter().flat_map(|&i| inputs(i)).copied().collect();
        let mut args = self.locate(r, &terms)?.into_iter();
        let tests: Vec<_> = indices
            .iter()
            .map(|&i| Test::Dynamic(i, args.by_ref().take(inputs(i).len()).collect()))
            .collect();
        self.retain_dynamic(r, &tests)
    }

    /// Current tightening tests (cone checks), plus dynamic rules whose
    /// inputs pin down in this cone. Unlike [Engine::locate], even actual
    /// columns may be expressed another way by cone inference. Also touches
    /// the inputs of all dynamic rules.
    pub fn tests(&mut self, r: &Rel) -> Step<Vec<Test>> {
        self.test_list(r, None)
    }

    fn test_list(&mut self, r: &Rel, skip: Option<Tm>) -> Step<Vec<Test>> {
        let q = self.q.clone();
        let mut terms = r.terms.clone();
        for d in q.cfg.dynamic.values() {
            terms.extend_from_slice(&d.inputs);
        }
        let w = self.theory(&terms)?;
        let mut checks = vec![];
        let cone = Cone::compute(&w.net, &r.terms, &mut checks);

        let mut tests: Vec<_> = checks.into_iter().map(Test::Plain).collect();
        let mut rules: Vec<_> = q.cfg.dynamic.iter().collect();
        rules.sort_by_cached_key(|&(i, _)| *q.cfg.order.get(i).unwrap_or(&0));
        for (&i, d) in rules {
            let mut inputs = d.inputs.as_slice();
            if let Some(rank) = skip {
                let (&last, xs) = inputs.split_last().unwrap();
                assert_eq!(last, rank);
                inputs = xs;
            }
            if let Some(args) = inputs.iter().map(|&t| cone.value(&w.net, t)).collect() {
                tests.push(Test::Dynamic(i, args));
            }
        }
        Ok(tests)
    }

    /// Like [Engine::tighten], including dynamic tests. See [Engine::tests].
    pub fn tighten_dynamic(&mut self, r: &Rel) -> Step<Rel> {
        let tests = self.tests(r)?;
        self.retain_dynamic(r, &tests)
    }
}
