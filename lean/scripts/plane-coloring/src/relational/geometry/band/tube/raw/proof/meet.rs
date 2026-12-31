//! Weighted-set intersection proof. Per meet, scan smaller input;
//! other input checked by rank. Reuse for repeated pairs of sets. Users
//! only need to validate a meet descriptor index for each actual call,
//! including nested folds.

use super::*;

impl Entries {
    pub(super) fn w(self) -> I {
        self.set.w()
    }
    pub(super) fn rank(self, s: Tm, q: Tm) -> Tm {
        self.key.rank(s.app(q))
    }
    pub(super) fn has(self, s: Tm, q: Tm, i: Tm) -> Tm {
        Tm::all(&[i.below(self.q.n()), s.eqb(self.set.row(i)), q.eqb(self.q.row(i))])
    }

    /// Deterministic membership at time t, including cursor
    pub(super) fn live(self, s: Tm, q: Tm, t: Tm) -> Tm {
        let i = self.rank(s, q);
        self.has(s, q, i).and(t.ult(self.until.row(i)))
    }

    /// establish rank = i given has
    pub(super) fn cursor(self, p: &mut Proof, i: Tm) {
        p.unfold(self.key, i);
        p.rank_inverse(self.key, i);
    }
}

/// A table of proven meets. Each set id in the raw entry universe.
#[derive(Clone, Copy)]
struct Pairs {
    a: Table,
    b: Table,
    c: Table,
    /// a high then b. sorted, for hint generation only.
    key: Table,
}

impl Pairs {
    fn new(d: &dict::Dict, w: I) -> Self {
        let mut rows = vec![];
        for (&[a, b], &c) in &d.sets.meets {
            if d.sets.sets[a].len() <= d.sets.sets[b].len() {
                rows.push((a, b, c));
            } else {
                rows.push((b, a, c));
            }
        }
        rows.sort_unstable();

        let n = rows.len();
        let a = tab(n, w, |i| rows[i].0);
        let b = tab(n, w, |i| rows[i].1);
        let c = tab(n, w, |i| rows[i].2);
        let i = Tm::index(n);
        Self { a, b, c, key: Table::map(n, a.row(i).app(b.row(i))) }
    }

    /// First lemma. Given pair and positive membership on both
    /// sides, prove positive membership in meet.
    ///
    /// Check every row of the join of pair with a member of its
    /// first set. At this row we compute the index in second set
    /// by rank. Check that if present, we can provide an output
    /// entry valid up through at least one input entry.
    fn lemma(self, e: Entries) -> Thm {
        let [row, q, t] = vars([self.a.bits(), PIPE, RANK_W]);
        let a = self.a.row(row);
        let b = self.b.row(row);
        let c = self.c.row(row);
        let mut p = Proof::new(&[row.below(self.a.n()), e.live(a, q, t), e.live(b, q, t)]);
        let i = e.rank(a, q);
        let j = e.rank(b, q);
        let join = crate::relational_algebra::eqjoin(self.a, e.set, I::MAX).unwrap();
        let k = join.prove(&mut p, row, i);

        let n = join.n();
        let (ok, out) = {
            let z = Tm::index(n);
            let row = join.left().row(z);
            let b = self.b.row(row);
            let c = self.c.row(row);
            let i = join.right().row(z);
            let q = e.q.row(i);
            let j = e.rank(b, q);

            let hit = e.has(b, q, j);
            let out = e.rank(c, q);
            // Keep output hint zero on misses.
            let out = hint(n, hit.mux(out, Tm::zero(out.w())));

            let last = |x| e.until.row(x);
            let ok = implies(
                hit,
                e.has(c, q, out).and(either(le(last(i), last(out)), le(last(j), last(out)))),
            );
            (ok, out)
        };
        p.check(n, k, ok);
        let out = out.at(k);
        e.cursor(&mut p, out);

        let last = |x| e.until.row(x);
        p.split_goal(le(last(i), last(out)), t.ult(last(out)), |p, left| {
            let idx = if left { i } else { j };
            p.lt_le_trans(t, last(idx), last(out));
        });
        p.prove(e.live(c, q, t))
    }

    /// Second lemma. Like first, but with whichever ordering, and
    /// allowing identity shortcut (no entry needed when a=b).
    fn agrees(self, a: Tm, b: Tm, i: Tm) -> Tm {
        self.a.row(i).eqb(a).and(self.b.row(i).eqb(b))
    }

    fn valid(self, a: Tm, b: Tm, i: Tm) -> Tm {
        either(
            a.eqb(b),
            i.below(self.a.n()).and(either(self.agrees(a, b, i), self.agrees(b, a, i))),
        )
    }

    fn result(self, a: Tm, b: Tm, i: Tm) -> Tm {
        a.eqb(b).mux(a, self.c.row(i))
    }

    fn call(self, e: Entries) -> Thm {
        let lemma = self.lemma(e);
        let [a, b, i, q, t] = vars([e.w(), e.w(), self.a.bits(), PIPE, RANK_W]);
        let mut p = Proof::new(&[self.valid(a, b, i), e.live(a, q, t), e.live(b, q, t)]);
        let h = e.live(self.result(a, b, i), q, t);

        p.split_goal(a.eqb(b), h, |p, same| {
            if !same {
                p.cases::<()>(self.agrees(a, b, i), |p, _| {
                    p.use_thm(lemma, &[i, q, t]);
                    assert!(p.knows(h)); // h already assumed false here
                    Ok(())
                })
                .unwrap();
            }
        });
        p.prove(h)
    }

    /// Index hint for a call in unary check space.
    fn index(self, n: I, a: Tm, b: Tm) -> Tm {
        let i = self.key.rank(a.app(b));
        let direct = i.below(self.a.n()).and(self.agrees(a, b, i));
        let i = direct.mux(i, self.key.rank(b.app(a)));
        hint(n, a.eqb(b).mux(Tm::zero(i.w()), i))
    }
}

#[derive(Clone, Copy)]
pub(super) struct Meets {
    pairs: Pairs,
    th: Thm,
}

impl Meets {
    pub fn new(d: &dict::Dict, e: Entries) -> Self {
        let pairs = Pairs::new(d, e.w());
        Self { pairs, th: pairs.call(e) }
    }
    pub fn batch(self, n: I) -> Batch {
        Batch { n, meets: self, steps: vec![] }
    }
}

/// Batch in unary check space. Computes binary meets by lookup.
/// Once valid, learn preserves membership throughout, given
/// membership in all inputs.
pub(super) struct Batch {
    n: I,
    meets: Meets,
    steps: Vec<[Tm; 3]>,
}

impl Batch {
    pub fn meet(&mut self, [a, b]: [Tm; 2]) -> Tm {
        let p = self.meets.pairs;
        let i = p.index(self.n, a, b);
        self.steps.push([a, b, i]);
        p.result(a, b, i)
    }

    pub fn fold(&mut self, sets: impl Iterator<Item = Tm>) -> Tm {
        sets.reduce(|a, b| self.meet([a, b])).unwrap()
    }

    pub fn valid(&self) -> Tm {
        Tm::all(
            &self
                .steps
                .iter()
                .map(|&[a, b, i]| self.meets.pairs.valid(a, b, i))
                .collect::<Vec<_>>(),
        )
    }

    pub fn learn(&self, p: &mut Proof, row: Tm, q: Tm, open: Tm) {
        for step in &self.steps {
            let [a, b, i] = step.map(|x| x.at(row));
            p.use_thm(self.meets.th, &[a, b, i, q, open]);
        }
    }
}
