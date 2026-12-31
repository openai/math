//! Rank-aware factoring.
//!
//! This specializes dynamic mode for the Band claim format:
//!
//! ```text
//! last input: rank
//! test: !(a && (cmp(b,rank) && rest)) || effect,
//! cmp(x,y): x < y or !(y < x)
//! ```
//!
//! The other subexpressions (a, b, rest, effect) do not use this rank
//! **input variable**. Thus a test at the true rank implies the test at
//! any smaller rank (other inputs and choice unchanged). The other inputs
//! may of course also depend on rank: we only vary the last input.
//!

use super::*;
use crate::joins::{Test, quick::norm};
use std::convert::Infallible;

/// Return b, strictness.
fn boundary(test: Tm, rank: Tm) -> (Tm, bool) {
    if let Node::Or(n, _) = test.node()
        && let Node::Not(g) = n.node()
        && let Node::And(_, t) = g.node()
        && let Node::And(cmp, _) = t.node()
    {
        if let Node::Ult(b, r) = cmp.node()
            && r == rank
        {
            return (b, true);
        }
        if let Node::Not(c) = cmp.node()
            && let Node::Ult(r, b) = c.node()
            && r == rank
        {
            return (b, false);
        }
    }
    panic!("expected rank comparison in citation format")
}

/// Assuming rank ≥ lower, apply partial tests (rank final argument
/// omitted) at lower. The dynamic discharge callback pays for precisely
/// the same key in the original proof at rank, implying the test at lower
/// needed by retain_with.
fn retain(
    p: &mut Proof,
    q: &Query,
    choices: &mut Choices,
    frame: &Frame,
    tests: &[Test],
    rank: Tm,
    lower: Tm,
    pos: Tm,
) -> Frame {
    assert!(p.knows(rank.ult(lower).not()));

    // pos is an expression in columns equal to lower at the cursor.
    let mut full = tests.to_vec();
    for t in &mut full {
        if let Test::Dynamic(_, args) = t {
            args.push(pos);
        }
    }

    frame.retain_with(
        p,
        q,
        &mut |p, i, k| {
            let d = &q.cfg.dynamic[&i];
            assert_eq!(d.inputs.last(), Some(&rank));
            p.assume(d.hypothesis(k));
            choices.push((i, k));

            let mut inputs = d.inputs.clone();
            *inputs.last_mut().unwrap() = lower;
            let test = d.apply(&inputs, k);
            if !p.knows(test) {
                let (b, strict) = boundary(test, lower);
                p.disprove::<Infallible>(test.not(), |p| {
                    // Test failure implies successful comparison at lower.
                    // Promote to rank, contradicting citation.
                    if strict {
                        p.lt_le_trans(b, lower, rank)
                    } else {
                        p.le_trans(b, lower, rank)
                    }
                    Ok(())
                })
                .unwrap();
                assert!(p.knows(test));
            }
        },
        &full,
    )
}

fn top(w: usize) -> Tm {
    Tm::lit(Bv::new(w + 1, 1).shl(w))
}

/// First rank where the row fails. One bit wider, so sentinel top is
/// greater than any actual rank. For a dynamic test that fails at max,
/// this is either b or b+1. Requires choice independent of final rank.
fn score(q: &Query, r: &Rel, w: usize, tests: &[Test]) -> Column {
    let top = top(w);
    let max = Tm::ones(w);

    fn min(xs: &[Tm]) -> Tm {
        if xs.len() == 1 {
            return xs[0];
        }
        let (a, b) = xs.split_at(xs.len() / 2);
        let (a, b) = (min(a), min(b));
        a.ult(b).mux(a, b)
    }

    let mut costs = vec![];
    let mut plain = vec![];
    for t in tests {
        match t {
            Test::Plain(t) => plain.push(*t),
            Test::Dynamic(i, args) => {
                let mut args = args.clone();
                args.push(max);
                let (test, _) = q.cfg.dynamic[i].computed(&args);
                let (b, strict) = boundary(test, max);
                let mut fail = b.resize(w + 1);
                if strict {
                    fail = fail.add(Tm::nat(w + 1, 1));
                }
                costs.push(test.mux(top, fail));
            }
        }
    }
    let best = if costs.is_empty() { top } else { min(&costs) };
    let expr = Tm::all(&plain).mux(best, Tm::zero(w + 1));
    frame::rows(r.n(), &[norm(r.frame.expand(expr))]).pop().unwrap()
}

impl Engine {
    /// Attach a score column: first rank at which the given partial tests
    /// would reject the row (or 2^w if none), where w = rank width and
    /// we change *only* the final inputs of dynamic tests. Plain tests
    /// are not affected. Rows and existing columns unchanged (order too).
    ///
    /// Also returns the new column header `s`, and records
    /// `rank.resize(w+1).ult(s)` in theory. This is how to use the
    /// score: once both are pinned, a further tighten can enforce
    /// the comparison, as if paying again for the tests.
    ///
    /// `s` may depend on the cursor. Marked opaque ([Engine::hide]).
    ///
    /// Requires dynamics in citation format (see rank.rs) and dynamic
    /// choices independent of the final input.
    pub fn score_tests(&mut self, r: &Rel, rank: Tm, tests: &[Test]) -> Step<(Tm, Rel)> {
        let w = rank.w();
        let table = Table::lit(score(&self.q, r, w, tests));
        let mut cols = r.frame.cols().to_vec();
        cols.push(table.row(Tm::index(r.n())));
        let s = table.row(r.frame.i());
        let frame = r.frame.with(cols);

        // If score ≤ rank, score is an actual rank (not top).
        // So the cursor would have to pass at the first failing rank;
        // use retain to derive the contradiction.
        let h = rank.resize(w + 1).ult(s);
        self.proof
            .disprove::<Infallible>(h.not(), |p| {
                p.threshold_low(rank, s);
                let pos = Tm::var(w + 1, r.terms.len());
                let mut list = vec![Test::Plain(pos.ult(top(w)))];
                list.extend_from_slice(tests);

                let filtered = retain(
                    p,
                    &self.q,
                    self.choices.as_mut().unwrap(),
                    &frame,
                    &list,
                    rank,
                    s.resize(w),
                    pos.resize(w),
                );
                assert_eq!(filtered.n(), 0);
                filtered.empty(p);
                Ok(())
            })
            .unwrap();
        self.record(h)?;
        self.hide(s);

        let mut terms = r.terms.clone();
        terms.push(s);
        Ok((s, self.rel(frame, terms)?))
    }
}
