//! Check many filters on one frame. It suffices to pay for one violated
//! check per row we discard! Besides plain full-frame checking, we can
//! permute the rows into intervals based on a violating check, and use
//! a unary assertion on just that interval.
//!
//! Coverage proof in this case:
//!   * sort stably by the interval label (using RA's permutation lemma),
//!     getting a cursor in the permuted frame;
//!   * under the assumption the cursor is in one of the discarded
//!     intervals, get a local cursor index, and derive contradiction by
//!     unary check;
//!   * case split ⇒ the cursor survives.

use super::{Frame, place};
use crate::joins::{Choices, Dynamic, Query, Test};
use crate::relational_algebra::{Bv, Column, DHashMap, Node, Proof, Table, Tm};
use std::convert::Infallible;

type Pay<'a> = dyn FnMut(&mut Proof, usize, Tm) + 'a;

impl Frame {
    /// Filter by terms in columns, all known at cursor. Result consists
    /// of the rows passing all checks. Preserves column values at cursor.
    pub fn retain(&self, p: &mut Proof, terms: &[Tm]) -> Self {
        self.check_filters(p, terms)
    }

    pub fn check_filters(&self, p: &mut Proof, terms: &[Tm]) -> Self {
        let tests: Vec<_> = terms.iter().copied().map(Test::Plain).collect();
        self.retain_dynamic(p, &Query::default(), &mut Vec::new(), &tests)
    }

    /// Keep the rows applying all predicates (`test.predicate(q)`).
    /// Requires plain predicates known at cursor. Dynamic ones add
    /// assumptions to the proof: `q.cfg.dynamic[&i].hypothesis(k)`
    /// for `(i,k)` recorded in choices.
    pub fn retain_dynamic(
        &self,
        p: &mut Proof,
        q: &Query,
        choices: &mut Choices,
        tests: &[Test],
    ) -> Self {
        self.retain_with(
            p,
            q,
            &mut |p, i, k| {
                p.assume(q.cfg.dynamic[&i].hypothesis(k));
                choices.push((i, k));
            },
            tests,
        )
    }

    pub(crate) fn retain_with(
        &self,
        p: &mut Proof,
        q: &Query,
        pay: &mut Pay<'_>,
        tests: &[Test],
    ) -> Self {
        if tests.is_empty() || self.n() == 0 {
            return self.clone();
        }
        let checks = self.checks(q, tests);
        let part = classify(self.n(), checks);
        self.check_partition(p, pay, part, true)
    }

    /// Labels: zero pass, 1-based failure index otherwise.
    fn check_partition(
        &self,
        p: &mut Proof,
        pay: &mut Pay<'_>,
        part: Partition,
        peel: bool,
    ) -> Self {
        if part.fails.is_empty() {
            return self.clone();
        }
        let identity = part.labels.is_sorted();
        let sparse = worth(self.n(), &part, identity);
        if !sparse {
            self.dense(p, pay, part)
        } else if peel
            && !identity
            && let Some(i) = part.majority()
        {
            // One check applies to most rows. Make its block dense.
            let (a, b) = part.peel(i);
            let frame = self.dense(p, pay, a);
            frame.check_partition(p, pay, b, false)
        } else {
            let (order, fails) = Order::new(p, self, identity, part);
            order.check(p, pay, fails)
        }
    }

    fn now_empty(&self) -> Self {
        Self::new(0, Tm::zero(0), self.cols.iter().map(|t| Tm::zero(t.w())).collect())
    }

    fn dense(&self, p: &mut Proof, pay: &mut Pay<'_>, part: Partition) -> Self {
        let n = self.n();
        let Partition { labels, pass, fails } = part;
        let conds: Vec<_> = fails
            .into_iter()
            .enumerate()
            .map(|(i, f)| f.apply(p, pay, self, Some((&labels, i + 1))))
            .collect();
        let cond = self.optimize(p, &[Tm::all(&conds)])[0];

        // Chosen tests refute all failing rows, so mask keeps cursor.
        if pass == 0 {
            p.check_at(n, self.i(), &[cond], Tm::bool(false));
            assert!(p.contradiction());
            return self.now_empty();
        }
        let mask = Table::intern(Column::from_fn(1, n, |i| Bv::bool(labels[i] == 0)));
        p.check_at(n, self.i(), &[cond], mask.row(Tm::index(n)));
        let f = crate::relational_algebra::filter(mask);
        let j = f.prove(p, self.i());
        Self::via(pass, j, &[(self, f.proj(), true)])
    }

    fn checks<'a>(&self, q: &'a Query, tests: &'a [Test]) -> Vec<Check<'a>> {
        let mut sub = Tm::subst_fn(|x| {
            let Node::Var(_, i) = x.node() else { unreachable!() };
            self.cols()[i]
        });
        tests
            .iter()
            .map(|test| match test {
                Test::Plain(t) => {
                    Check { pred: sub(*t), key: None, args: std::slice::from_ref(t), recipe: None }
                }
                Test::Dynamic(i, args) => {
                    let d = &q.cfg.dynamic[i];
                    let cols: Vec<_> = args.iter().copied().map(&mut sub).collect();
                    let (pred, k) = d.computed(&cols);
                    Check { pred, key: Some(k), args, recipe: Some((*i, d)) }
                }
            })
            .collect()
    }
}

#[derive(Clone, Copy)]
struct Check<'a> {
    // Unary expressions for classification.
    pred: Tm,
    key: Option<Tm>,

    // Derivation: plain positional predicate or dynamic inputs.
    args: &'a [Tm],
    recipe: Option<(usize, &'a Dynamic)>,
}

struct Failure<'a> {
    len: usize,
    check: Check<'a>,
    keys: Option<Column>,
}

impl Failure<'_> {
    /// Emit unary constraint. Sparse: frame restricted to block.
    /// Dense: base frame, arbitrary dynamic choices outside block.
    fn apply(
        self,
        p: &mut Proof,
        pay: &mut Pay<'_>,
        frame: &Frame,
        dense: Option<(&[usize], usize)>,
    ) -> Tm {
        let Some((i, d)) = self.check.recipe else {
            return frame.expand(self.check.args[0]);
        };
        let mut keys = self.keys.unwrap();
        if let Some((labels, k)) = dense
            && self.len != frame.n()
        {
            // Extend to a choice on all rows. Repeat through don't-care
            // regions to help locality (lookup cost).
            let mut n = 0usize;
            keys = Column::from_fn(keys.w(), labels.len(), |j| {
                n += (labels[j] == k) as usize;
                keys.get(n.saturating_sub(1))
            });
        }
        let keys = Table::intern(keys);
        let k = keys.row(frame.i());
        pay(p, i, k);
        d.apply(&frame.expand_many(self.check.args), keys.row(Tm::index(frame.n())))
    }
}

struct Partition<'a> {
    labels: Vec<usize>, // zero pass, 1-based index into fails otherwise
    pass: usize,
    fails: Vec<Failure<'a>>,
}

impl Partition<'_> {
    /// Candidate for peeling.
    fn majority(&self) -> Option<usize> {
        let n = self.labels.len();
        self.fails.iter().position(|f| n - f.len <= n / 7)
    }

    /// Check the i'th failure first (with all other rows passing);
    /// on survivors, handle the rest.
    fn peel(mut self, i: usize) -> (Self, Self) {
        let f = self.fails.remove(i);
        let m = self.labels.len() - f.len;
        let mut rest = Vec::with_capacity(m);
        for k in &mut self.labels {
            if *k == i + 1 {
                *k = 1;
            } else {
                rest.push(if *k > i + 1 { *k - 1 } else { *k });
                *k = 0;
            }
        }
        let labels = std::mem::replace(&mut self.labels, rest);
        (Self { labels, pass: m, fails: vec![f] }, self)
    }
}

fn classify(n: usize, checks: Vec<Check<'_>>) -> Partition<'_> {
    let (program, map) =
        crate::joins::quick::decision(&[Tm::index(n)], checks.iter().map(|c| (c.pred, c.key)));
    let mut part = Partition { labels: Vec::with_capacity(n), pass: 0, fails: vec![] };
    let mut index = vec![0; checks.len()];
    program.scan(n, |_, result| {
        let Some((j, key)) = result else {
            part.pass += 1;
            part.labels.push(0);
            return;
        };
        let i = map[j];
        if index[i] == 0 {
            let keys = checks[i].key.map(|k| Column::new(k.w()));
            part.fails.push(Failure { len: 0, check: checks[i], keys });
            index[i] = part.fails.len();
        }
        let k = index[i];
        let f = &mut part.fails[k - 1];
        if let Some(key) = key {
            f.keys.as_mut().unwrap().push(&key);
        }
        f.len += 1;
        part.labels.push(k);
    });
    part
}

struct Order<'a> {
    base: &'a Frame,
    perm: Option<Table>, // new to old
    pass: usize,
    j: Tm, // cursor in new indices, below base.n()
}

struct Block {
    start: usize,
    proj: Table,
    space: Frame, // single column (failed check)
}

impl<'a> Order<'a> {
    fn new<'b>(
        p: &mut Proof,
        base: &'a Frame,
        identity: bool,
        part: Partition<'b>,
    ) -> (Self, Vec<Failure<'b>>) {
        let Partition { labels, pass, fails } = part;
        let i = base.i();
        if identity {
            return (Self { base, perm: None, j: i, pass }, fails);
        }

        // Witness a permutation sorting by labels.
        let n = labels.len();
        let k = crate::relational_algebra::bits(fails.len());
        let key = Table::intern(Column::from_fn(k, n, |i| Bv::new(k, labels[i])));

        let mut next = vec![0];
        let mut start = pass;
        for f in &fails {
            next.push(start);
            start += f.len;
        }
        let mut src = vec![0; n];
        for (r, t) in labels.into_iter().enumerate() {
            src[next[t]] = r;
            next[t] += 1;
        }
        let w = i.w();
        let perm = Table::intern(Column::from_fn(w, n, |i| Bv::new(w, src[i])));
        let j = p.invert(key, perm, i);
        (Self { base, perm: Some(perm), j, pass }, fails)
    }

    fn start(&self, n: usize) -> Tm {
        Tm::nat(self.j.w(), n)
    }

    fn project(&self, n: usize, global: Tm) -> Table {
        Table::map(n, self.perm.map_or(global, |t| t.row(global)))
    }

    fn block(&self, p: &mut Proof, pay: &mut Pay<'_>, start: usize, f: Failure) -> Block {
        let s = self.start(start);
        let idx = Tm::index(f.len);
        let proj = self.project(f.len, idx.resize(s.w()).add(s));
        let i = self.j.sub(s).resize(idx.w());
        // Valid frame once the interval bound on j is in effect.
        let space = Frame::via(f.len, i, &[(self.base, proj, true)]);
        let cond = f.apply(p, pay, &space, None);
        Block { start, proj, space: space.with(vec![cond]) }
    }

    fn check(self, p: &mut Proof, pay: &mut Pay<'_>, fails: Vec<Failure>) -> Frame {
        let pass = self.pass;
        let mut end = pass;
        let blocks: Vec<_> = fails
            .into_iter()
            .map(|f| {
                let start = end;
                end += f.len;
                self.block(p, pay, start, f)
            })
            .collect();
        place::prepare(
            &blocks.iter().map(|b| (&*b.space.space, b.space.cols[0])).collect::<Vec<_>>(),
        );

        // Prove j < pass by refuting j ≥ pass, in which case j would
        // be in one of the excluded blocks.
        p.disprove(self.j.ult(self.start(pass)).not(), |branch| self.bad(branch, &blocks)).unwrap();

        let i = p.bound(self.j, pass);
        if pass == 0 {
            assert!(p.contradiction());
            return self.base.now_empty();
        }

        let proj = self.project(pass, Tm::index(pass).resize(self.j.w()));
        p.unfold(proj, i);
        Frame::via(pass, i, &[(self.base, proj, true)])
    }

    /// Derive contradiction given bounds placing j in this range of blocks.
    fn bad(&self, p: &mut Proof, blocks: &[Block]) -> Result<(), Infallible> {
        if let [b] = blocks {
            let i = p.local_index(self.j, b.start, b.proj.n());
            assert_eq!(i, b.space.i());
            p.unfold(b.proj, i);
            let cond = b.space.optimize(p, b.space.cols())[0];
            p.check_at(b.space.n(), i, &[cond], Tm::bool(false));
            Ok(())
        } else {
            let (a, b) = blocks.split_at(blocks.len() / 2);
            let test = self.j.ult(self.start(b[0].start));
            p.cases(test, |branch, left| self.bad(branch, if left { a } else { b }))
        }
    }
}

/// Estimate savings by counting expensive ops used by only a subset
/// of checks. Approximate that subset with an interval.
fn worth(n: usize, part: &Partition, identity: bool) -> bool {
    if n < 512 {
        return false;
    }
    let fails = &part.fails;
    let nodes = Tm::postorder(fails.iter().map(|f| f.check.pred));
    let mut span = DHashMap::default();
    fn use_at(span: &mut DHashMap<Tm, (usize, usize)>, x: Tm, a: usize, b: usize) {
        let e = span.entry(x).or_insert((a, b));
        e.0 = e.0.min(a);
        e.1 = e.1.max(b);
    }
    let mut end = part.pass;
    for f in fails {
        use_at(&mut span, f.check.pred, end, end + f.len);
        end += f.len;
    }
    let mut savings = 0u128;
    for t in nodes.into_iter().rev() {
        let (a, b) = span[&t];
        let op = t.node();
        let factor = match op {
            Node::Rank(..) => 5,
            Node::Row(_, i) if !could_be_identity(i) => 2,
            Node::Mul(..) | Node::Udiv(..) | Node::Umod(..) => 1,
            _ => 0,
        };
        savings += factor * ((n - (b - a)) as u128);
        op.map(|x| use_at(&mut span, x, a, b));
    }

    let permute = if identity {
        0
    } else if part.pass > 0 {
        1
    } else {
        3
    };
    savings > permute * (n as u128) + 2000 * (fails.len() as u128)
}

fn could_be_identity(mut t: Tm) -> bool {
    while let Node::Extract(0, _, x) = t.node() {
        t = x;
    }
    matches!(t.node(), Node::Var(..))
}
