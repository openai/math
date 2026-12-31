//! Relations in proof generation. Each frame describes a concrete finite
//! table (tuple of column expressions), and a hypothetical row index:
//! the cursor. With frame operations we can change the relation, keeping
//! track of facts at the cursor.

use crate::relational_algebra::{Column, Node, Proof, Table, Tm};
use std::rc::Rc;

/// Invariant on use with a proof `p`:
/// * `p.knows(self.i().below(self.n()))`
/// * any via-parents valid too; `p.equal(proj.row(self.i()), parent.i())`
/// * all via-projections in bounds (on every index)
///
/// `p` contains any cursor knowledge via unary expressions applied at
/// `self.i()`.
#[derive(Clone)]
pub struct Frame {
    space: Rc<Space>,
    cols: Rc<Vec<Tm>>,
}

struct Space {
    n: usize,
    i: Tm,
    cache: place::Cache,
    parents: Vec<(Rc<Space>, Table, bool)>,
}

impl Frame {
    pub fn n(&self) -> usize {
        self.space.n
    }
    pub fn i(&self) -> Tm {
        self.space.i
    }
    pub fn cols(&self) -> &[Tm] {
        &self.cols
    }

    /// Construct with unary column expressions and a cursor.
    pub fn new(n: usize, i: Tm, cols: Vec<Tm>) -> Self {
        Self::via(n, i, &[]).with(cols)
    }

    /// A new space with columns obtained from one or more parents by
    /// pullback along projection tables (parent-major order).
    /// Last arg per edge is a cost hint: monotone?
    pub fn via(n: usize, i: Tm, edges: &[(&Frame, Table, bool)]) -> Self {
        assert_eq!(crate::relational_algebra::bits(n), i.w());
        let mut cols = Vec::new();
        let mut parents = Vec::new();
        for &(f, t, cheap) in edges {
            assert_eq!(t.n(), n);
            assert_eq!(t.w(), f.i().w());
            parents.push((f.space.clone(), t, cheap));
            let x = t.row(Tm::index(n));
            cols.extend(f.cols.iter().copied().map(Tm::subst_fn(|_| x)));
        }
        Self {
            space: Rc::new(Space { n, i, parents, cache: place::Cache::default() }),
            cols: Rc::new(cols),
        }
    }

    /// Keep the space, replace columns with given unary expressions.
    pub fn with(&self, cols: Vec<Tm>) -> Self {
        Self { space: self.space.clone(), cols: Rc::new(cols) }
    }

    /// Likewise replace columns, with terms in the previous columns
    /// (tuple index as variable number).
    pub fn map(&self, terms: &[Tm]) -> Self {
        self.with(self.expand_many(terms))
    }

    /// Re-index term(s) in columns, yielding unary expressions.
    pub fn expand_many(&self, terms: &[Tm]) -> Vec<Tm> {
        terms
            .iter()
            .copied()
            .map(Tm::subst_fn(|v| {
                let Node::Var(_, j) = v.node() else { unreachable!() };
                self.cols[j]
            }))
            .collect()
    }

    pub fn expand(&self, term: Tm) -> Tm {
        self.expand_many(&[term])[0]
    }

    /// Evaluate unary expression(s), optimizing with space heritage.
    /// Given frame invariant:
    /// * Values identical on all rows.
    /// * Provably equal (in `p`) when instantiated at cursor.
    /// Intended for when emitting a check on these expressions.
    pub fn optimize(&self, p: &mut Proof, unary: &[Tm]) -> Vec<Tm> {
        place::optimize(p, &self.space, unary)
    }

    pub fn expr(&self, p: &mut Proof, term: Tm) -> Tm {
        self.optimize(p, &[self.expand(term)])[0]
    }

    pub fn empty(&self, p: &mut Proof) -> bool {
        if self.n() != 0 {
            return false;
        }
        if !p.contradiction() {
            p.check_at(0, self.i(), &[], Tm::bool(false));
        }
        assert!(p.contradiction());
        true
    }

    /// Assertion: columns agree with terms at cursor.
    pub fn check(&self, p: &mut Proof, terms: &[Tm]) {
        assert!(p.knows(self.i().below(self.n())));
        assert_eq!(self.cols.len(), terms.len());
        for (&c, &t) in self.cols.iter().zip(terms) {
            assert!(p.equal(c.at(self.i()), t), "column for {t:?} not known");
        }
    }

    /// Restrict by unary condition (often a result of `optimize` or
    /// `expr`) known at cursor. Preserves column count. Columns applied
    /// to new cursor provably equal old at old cursor.
    pub fn restrict(&self, p: &mut Proof, cond: Tm) -> Self {
        let mask = Table::map(self.n(), cond);
        p.unfold(mask, self.i());
        let f = crate::relational_algebra::filter(mask);
        if f.n() == self.n() {
            return self.clone();
        }
        let j = f.prove(p, self.i());
        Self::via(f.n(), j, &[(self, f.proj(), true)])
    }

    /// Equijoin. Keys are terms in columns; known to agree at cursors.
    /// New columns old columns of both sides; cursor preserves column values.
    pub fn eqjoin(
        &self,
        right: &Frame,
        p: &mut Proof,
        kl: Tm,
        kr: Tm,
        max: usize,
    ) -> Result<Self, usize> {
        self.bandjoin(right, p, kl, kl, kr, max)
    }

    /// Like [Frame::eqjoin], with matching condition low ≤ key ≤ high
    /// instead of equality (know both negated strict inequalities).
    /// Row order: left row, then right key, then right row.
    pub fn bandjoin(
        &self,
        right: &Frame,
        p: &mut Proof,
        low: Tm,
        high: Tm,
        key: Tm,
        max: usize,
    ) -> Result<Self, usize> {
        let l = Table::map(self.n(), self.expr(p, low));
        let h = if high == low { l } else { Table::map(self.n(), self.expr(p, high)) };
        let y = Table::map(right.n(), right.expr(p, key));
        let join = crate::relational_algebra::bandjoin(l, h, y, max)?;
        p.unfold(l, self.i());
        if l != h {
            p.unfold(h, self.i());
        }
        p.unfold(y, right.i());
        let j = join.prove(p, self.i(), right.i());
        // Expose right-data transport via the intermediate space
        // sorted on the join key, permitting placement there.
        let (pos, back) = join.via_sorted();
        let sorted;
        let r = if let Some(back) = back {
            sorted = Self::via(right.n(), pos.row(j), &[(right, back, false)]);
            &sorted
        } else {
            right
        };
        Ok(Self::via(join.n(), j, &[(self, join.left(), true), (r, pos, false)]))
    }
}

pub(crate) fn rows(n: usize, outputs: &[Tm]) -> Vec<Column> {
    let t = Tm::index(n);
    let col = Column::from_fn(t.w(), n, |i| crate::relational_algebra::Bv::new(t.w(), i));
    crate::relational_algebra::Program::new(&[t], outputs).eval(n, &[&col])
}
mod place;
mod retain;
