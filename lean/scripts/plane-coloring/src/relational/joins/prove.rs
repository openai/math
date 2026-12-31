//! Submit a plan to the RA proof IR.
//!
//! Work under the hypothesis of a counterexample. Maintain an RA proof
//! state (for equational reasoning), a finite relation of candidate rows
//! and an index selecting a row that agrees with that counterexample on
//! certain terms. This is like following the relation forward on a single
//! input, while any heavy computation (checking facts about the concrete
//! tables) takes place in unary assertions.
//!
//! The initial relation is a single empty tuple. A source scan derives its
//! own cursor selecting a row agreeing with a scanned term. The plan draws
//! equational conclusions from our agreement facts, allowing us to:
//!
//! * filter: one or more expressions known to be true at the cursor;
//! * join: expressions on either side known to agree.
//!
//! RA macros justify that each step can find a matching row of the new
//! relation with the same data at the cursor as before. Eventually the
//! relation should become empty (or an equational contradiction found).
//! We may branch (on a computed bit), arguing under each new hypothesis.

use crate::joins::frame::{Frame, rows};
use crate::joins::{
    Choices, Error, Query,
    search::{Join, State, Step},
};
use crate::relational_algebra::{Proof, Thm, Tm};
use std::collections::BTreeMap;

impl Query {
    /// Request a proof in the RA IR. On success, returns `Thm` with
    /// hypotheses `self.hyps()` and conclusion `Tm::bool(false)`.
    pub fn prove(&self) -> Result<Thm, Error> {
        self.derive(None)
    }

    /// As [Query::prove], but with instances of dynamic rules.
    ///
    /// The hypotheses are among [Query::static_hyps] and
    /// `self.cfg.dynamic[&i].hypothesis(k)` for returned pairs `(i,k)`.
    /// Choices can mention query variables (including hints, rule keys and
    /// dynamic inputs).
    pub fn prove_dynamic(&self) -> Result<(Thm, Choices), Error> {
        let mut choices = vec![];
        let thm = self.derive(Some(&mut choices))?;
        Ok((thm, choices))
    }

    fn derive(&self, dynamic: Option<&mut Choices>) -> Result<Thm, Error> {
        let init = State::new(self, vec![]);
        let hs = if dynamic.is_some() { self.static_hyps() } else { self.hyps() };
        let mut p = Proof::new(&hs);
        prove(self, dynamic, &mut p, Frame::new(1, Tm::zero(1), vec![]), init)?;
        assert!(p.contradiction());
        Ok(p.prove(Tm::bool(false)))
    }
}

fn extend(p: &mut Proof, c: Frame, spec: Join, q: &Query) -> Result<Frame, Error> {
    let Join { term, n, checks, key_left, key_right } = spec;
    let r = Frame::new(n, p.bound(term, n), vec![Tm::index(n).resize(term.w())]);
    r.check(p, &[term]);
    let r = r.check_filters(p, &checks);
    if r.empty(p) || p.contradiction() {
        return Ok(c);
    }
    r.check(p, &[term]);
    if c.cols().is_empty() && key_left.w() == 0 {
        return Ok(r);
    }
    let max = q.cfg.max_rows;
    c.eqjoin(&r, p, key_left, key_right, max)
        .map_err(|n| Error::Other(format!("join exceeds {max} (size {n})")))
}

fn prove(
    q: &Query,
    mut dynamic: Option<&mut Choices>,
    p: &mut Proof,
    mut c: Frame,
    mut s: State,
) -> Result<(), Error> {
    loop {
        if p.contradiction() || c.empty(p) {
            return Ok(());
        }

        c.check(p, s.cols());

        match s.step(q).map_err(Error::Other)? {
            Step::Theory(log, next) => {
                log.replay(p);
                let Some(next) = next else {
                    assert!(p.contradiction());
                    return Ok(());
                };
                s = next;
            }
            Step::Filter(tests, next) => {
                let tests: Vec<_> = tests.into_iter().map(|f| f.test()).collect();
                c = if let Some(ds) = dynamic.as_deref_mut() {
                    c.retain_dynamic(p, q, ds, &tests)
                } else {
                    let terms: Vec<_> = tests.iter().map(|t| t.predicate(q)).collect();
                    c.check_filters(p, &terms)
                };
                s = next;
            }
            Step::Extend(join, next) => {
                c = extend(p, c, join, q)?;
                s = next;
            }
            Step::Models(vals) => {
                let m: BTreeMap<_, _> = vals
                    .into_iter()
                    .map(|(v, t)| {
                        // Use the first row.
                        (v, c.expand(t).eval(|x| crate::relational_algebra::Bv::zero(x.w())))
                    })
                    .collect();
                assert!(Tm::all(&q.hyps()).eval(|t| m[&t].clone()).to_bool());
                return Err(Error::Model(m));
            }

            Step::Split(cond, _, lo, hi) => {
                let mask = c.expr(p, cond);
                let v = rows(c.n(), &[mask]).pop().unwrap();
                let pop = (0..c.n()).filter(|&j| v.word(j, 0) != 0).count();
                if pop == 0 {
                    p.check_at(c.n(), c.i(), &[], mask.not());
                    s = lo;
                } else if pop == c.n() {
                    p.check_at(c.n(), c.i(), &[], mask);
                    s = hi;
                } else {
                    // Recurse with a new hypothesis for the high branch.
                    p.disprove(mask.at(c.i()), |branch| {
                        let d = c.restrict(branch, mask);
                        prove(q, dynamic.as_deref_mut(), branch, d, hi)
                    })?;

                    // Consequently the low hypothesis holds.
                    c = c.restrict(p, mask.not());
                    s = lo;
                }
            }
        }
    }
}
