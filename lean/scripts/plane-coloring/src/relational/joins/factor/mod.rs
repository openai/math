//! Optional imperative query proofs with relational factorizations.
//!
//! This layer allows more custom planning, with scripts (in Rust) computing
//! and transforming a number of relations on hypothetical solutions.
//! For the cost-critical queries where this is used, intermediate joins can
//! be extremely large unless one exploits redundancy or other structure.
//! For example, one can deduplicate on masks or codes, or slice relations
//! into equivalence classes, effectively factoring the join.
//!
//! Record equational proofs of the relations used in each factorization.
//!

use std::rc::Rc;

use crate::joins::{
    Choices, Query,
    cone::Cone,
    frame::{self, Frame},
    theory,
};
use crate::relational_algebra::{Bv, Column, Node, Proof, Table, Thm, Tm, bits};

/// Engine steps can short-circuit as soon as the branch is proved.
pub type Step<T = ()> = Result<T, Closed>;

/// Marker for `?` propagation.
#[derive(Debug)]
pub struct Closed;

#[track_caller]
fn complete(proof: &Proof) {
    assert!(proof.contradiction(), "factor script: expected contradiction");
}

/// Like [Query::prove], with a manual script instead of hints.
/// `cfg` supplies max_rows and trace; no support extraction.
/// Panics on failure (e.g. insufficient hints).
pub fn prove(q: &Query, script: impl FnOnce(&mut Engine) -> Step) -> Thm {
    let mut e = run(q, false, script);
    e.proof.prove(Tm::bool(false))
}

/// Like [Query::prove_dynamic], with a manual script instead of hints.
///
/// Uses only static hypotheses in theory and regular operations such as
/// [Engine::tighten]. Use [Engine::tighten_dynamic] and related methods
/// to bring dynamic rules into play.
pub fn prove_dynamic(q: &Query, script: impl FnOnce(&mut Engine) -> Step) -> (Thm, Choices) {
    let mut e = run(q, true, script);
    let th = e.proof.prove(Tm::bool(false));
    (th, e.choices.unwrap())
}

fn run(q: &Query, dynamic: bool, script: impl FnOnce(&mut Engine) -> Step) -> Engine {
    let facts = if dynamic { q.static_hyps() } else { q.hyps() };
    let mut e = Engine {
        q: Rc::new(q.clone()),
        choices: dynamic.then(Vec::new),
        proof: Proof::new(&facts),
        initial: Rc::new(facts.clone()),
        facts,
        branch: vec![],
        roots: vec![],
        world: None,
        opaque: Default::default(),
        seen: Default::default(),

        max_rows: q.cfg.max_rows,
    };
    if !e.proof.contradiction() {
        let _ = script(&mut e);
        complete(&e.proof);
    }
    e
}

/// Extend a single branch of a join plan.
#[derive(Clone)]
pub struct Engine {
    proof: Proof,
    q: Rc<Query>,
    choices: Option<Choices>,

    // The theory knows facts ++ branch.
    initial: Rc<Vec<Tm>>,
    facts: Vec<Tm>,
    branch: Vec<Tm>,
    roots: Vec<Tm>,
    opaque: crate::relational_algebra::DHashSet<Tm>,
    seen: crate::relational_algebra::DHashSet<Tm>,
    world: Option<Rc<theory::World>>,

    pub max_rows: usize,
}

/// Represents a relation witnessing possible values of certain terms
/// (its columns). More precisely we use [Frame], already supplying
/// cursor and index arithmetic; the terms are its column headers.
///
/// Invariant on use: each declared term is provably equal to its column
/// at the cursor. Don't use relations outside their branch.
#[derive(Clone)]
pub struct Rel {
    terms: Vec<Tm>,
    frame: Frame,
}

impl Rel {
    pub fn n(&self) -> usize {
        self.frame.n()
    }
    pub fn terms(&self) -> &[Tm] {
        &self.terms
    }
    pub fn frame(&self) -> &Frame {
        &self.frame
    }

    /// A term in column variables applied to the declared terms.
    pub fn at(&self, pos: Tm) -> Tm {
        self.at_many(&[pos])[0]
    }
    fn at_many(&self, positions: &[Tm]) -> Vec<Tm> {
        positions
            .iter()
            .copied()
            .map(Tm::subst_fn(|v| {
                let Node::Var(_, i) = v.node() else { unreachable!() };
                self.terms[i]
            }))
            .collect()
    }

    pub fn pos(&self, i: usize) -> Tm {
        Tm::var(self.terms[i].w(), i)
    }
    pub fn cols(&self) -> Vec<Tm> {
        (0..self.terms.len()).map(|i| self.pos(i)).collect()
    }

    /// Positional expressions to new columns. Values via fieldwise evaluation.
    pub fn map(&self, pos: &[Tm]) -> Self {
        Self { terms: self.at_many(pos), frame: self.frame.map(pos) }
    }

    /// Current column values; for script inspection/heuristics.
    pub fn data(&self) -> Vec<Column> {
        frame::rows(self.n(), self.frame.cols())
    }
}

impl Engine {
    /// Query this engine is working on.
    pub fn query(&self) -> &Query {
        &self.q
    }

    /// Low-level access. Do not add hypotheses.
    pub fn proof(&mut self) -> &mut Proof {
        &mut self.proof
    }

    pub fn alive(&self) -> Step {
        if self.proof.contradiction() { Err(Closed) } else { Ok(()) }
    }

    fn theory(&mut self, ts: &[Tm]) -> Step<Rc<theory::World>> {
        self.alive()?;
        if let Some(w) = &self.world {
            if ts.iter().all(|t| self.seen.contains(t)) {
                return Ok(w.clone());
            }
        }
        self.roots.extend_from_slice(ts);
        let hyps: Vec<_> = self.facts.iter().chain(&self.branch).copied().collect();
        fn visit(
            t: Tm,
            opaque: &crate::relational_algebra::DHashSet<Tm>,
            seen: &mut crate::relational_algebra::DHashSet<Tm>,
            out: &mut Vec<Tm>,
        ) {
            if seen.insert(t) {
                if !opaque.contains(&t) {
                    t.node().map(|x| visit(x, opaque, seen, out));
                }
                out.push(t);
            }
        }
        self.seen.clear();
        let mut terms = Vec::new();
        for &t in self.roots.iter().chain(&hyps) {
            visit(t, &self.opaque, &mut self.seen, &mut terms);
        }
        let (log, w) = theory::build_terms(&terms, &hyps, &self.opaque);
        log.replay(&mut self.proof);
        self.alive()?;
        let w = Rc::new(w.expect("theory contradiction"));
        self.world = Some(w.clone());
        Ok(w)
    }

    /// Mark a term as opaque to cone inference: suppress descending
    /// through this term to find structure, gates etc. It still participates
    /// in e-graph reasoning. Can also lose previous roots if mentioned only
    /// via this term as a subterm; touch again if needed.
    pub fn hide(&mut self, t: Tm) {
        if self.opaque.insert(t) {
            self.world = None;
        }
    }

    /// Bring terms into play (can give more cuts or consequences). Automatic
    /// for terms needed for cone inference; batching can be cheaper.
    pub fn touch(&mut self, ts: &[Tm]) -> Step {
        self.theory(ts)?;
        Ok(())
    }

    /// Select fewer facts in theory. Does not affect the proof state's
    /// hypotheses. Starts theory with no extra roots. In particular can
    /// avoid gratuitous work in [Engine::tighten].
    ///
    /// Supply a subset of initial hypotheses. Branch facts automatically
    /// included too.
    pub fn focus(&mut self, facts: &[Tm]) {
        self.facts.clear();
        self.facts.extend_from_slice(facts);
        self.roots.clear();
        self.world = None;
    }

    /// Inverse of [Engine::focus].
    pub fn all(&mut self) {
        self.focus(&self.initial.clone())
    }

    /// Forget branch facts in theory (not in the proof state).
    /// Neither [Engine::all] nor [Engine::focus] restores them.
    /// Useful to isolate cone behavior of a subproof.
    pub fn forget_branch(&mut self) {
        self.branch.clear();
        self.roots.clear();
        self.world = None;
    }

    /// Construct or relabel manually. Requires invariant.
    pub fn rel(&mut self, frame: Frame, terms: Vec<Tm>) -> Step<Rel> {
        frame.check(&mut self.proof, &terms);
        frame.empty(&mut self.proof);
        self.alive()?;
        Ok(Rel { terms, frame })
    }

    /// Via exact column names or, failing that, the cone of functional
    /// dependencies, express these terms as positional expressions on R.
    /// Values agree provably at cursor.
    ///
    /// Needn't track provenance or write explicit keys when not necessary.
    /// But beware: on potentially inconsistent rows, the values for
    /// *non*-column terms aren't necessarily as the syntax suggests.
    /// E.g. for a theoretical hypothesis the value will typically be
    /// constant-true, not a useful filter.
    #[track_caller]
    pub fn locate(&mut self, r: &Rel, ts: &[Tm]) -> Step<Vec<Tm>> {
        let xs = self.try_locate(r, ts)?;
        if let Some(i) = xs.iter().position(Option::is_none) {
            panic!("term {i} {:?} not in cone (cols {:?})", ts[i], r.terms);
        }
        let xs = xs.into_iter().map(Option::unwrap).collect::<Vec<_>>();
        r.frame.map(&xs).check(&mut self.proof, ts);
        self.alive()?;
        Ok(xs)
    }

    pub fn try_locate(&mut self, r: &Rel, ts: &[Tm]) -> Step<Vec<Option<Tm>>> {
        self.express(&r.terms, ts)
    }

    /// Infer positional expressions as in [Engine::locate], without
    /// supplying a concrete relation.
    pub fn express(&mut self, cols: &[Tm], ts: &[Tm]) -> Step<Vec<Option<Tm>>> {
        let mut xs: Vec<_> = ts
            .iter()
            .map(|t| cols.iter().position(|u| t == u).map(|i| Tm::var(t.w(), i)))
            .collect();
        if xs.iter().any(Option::is_none) {
            let mut terms = cols.to_vec();
            terms.extend_from_slice(ts);
            let w = self.theory(&terms)?;
            let cone = Cone::compute(&w.net, cols, &mut vec![]);
            for (x, &t) in xs.iter_mut().zip(ts) {
                if x.is_none() {
                    *x = cone.value(&w.net, t);
                }
            }
        }
        Ok(xs)
    }

    /// Keep rows (including order/duplicates), new columns named by ts.
    /// See [Engine::locate].
    #[track_caller]
    pub fn select(&mut self, r: &Rel, ts: &[Tm]) -> Step<Rel> {
        let pos = self.locate(r, ts)?;
        Ok(Rel { terms: ts.to_vec(), frame: r.frame.map(&pos) })
    }

    /// For each row, emit its set bits in ascending order as new last column.
    /// Requires locatable mask of positive width, i.w() = bits(mask.w()-1),
    /// and mask.lshr(i).resize(1) known. Does not enforce max_rows.
    #[track_caller]
    pub fn expand_mask(&mut self, r: &Rel, mask: Tm, i: Tm) -> Step<Rel> {
        let pos = self.locate(r, &[mask])?[0];
        let x = r.frame.i();
        let t = Table::map(r.n(), r.frame.expr(&mut self.proof, pos));
        self.proof.unfold(t, x);
        let (tags, cur) = self.proof.mask_expand(t, x, i);

        self.proof.project(x, i);
        let tag = tags.row(Tm::index(tags.n()));
        let proj = Table::map(tags.n(), tag.extract(i.w(), x.w()));
        self.proof.unfold(proj, cur);
        assert!(self.proof.equal(proj.row(cur), x));

        let frame = Frame::via(tags.n(), cur, &[(&r.frame, proj, true)]);
        let mut cols = frame.cols().to_vec();
        cols.push(tag.resize(i.w()));
        let mut terms = r.terms.clone();
        terms.push(i);
        self.rel(frame.with(cols), terms)
    }

    /// Single row with no columns.
    pub fn unit(&mut self) -> Step<Rel> {
        self.rel(Frame::new(1, Tm::zero(1), vec![]), vec![])
    }

    /// Scan possible values of t using explicit bound inferred in theory
    /// (including syntactically explicit < comparisons) or width.
    #[track_caller]
    pub fn scan(&mut self, t: Tm) -> Step<Rel> {
        let w = self.theory(&[t])?;
        let mut n = if t.w() >= (usize::BITS as usize) { usize::MAX } else { 1 << t.w() };
        for &(s, m) in &w.bounds {
            if m < n && t.w() == s.w() && self.proof.equal(s, t) {
                n = m;
            }
        }
        self.alive()?;
        self.range(t, n)
    }

    /// Like [Engine::scan], with explicit bound known per Proof::bound.
    #[track_caller]
    pub fn range(&mut self, t: Tm, n: usize) -> Step<Rel> {
        self.alive()?;

        assert!(n <= self.max_rows, "scan {n} too large");
        let i = self.proof.bound(t, n);
        self.rel(Frame::new(n, i, vec![Tm::index(n).resize(t.w())]), vec![t])
    }

    /// Using all checks derived in cone, filter R. May reorder rows.
    pub fn tighten(&mut self, r: &Rel) -> Step<Rel> {
        let w = self.theory(&r.terms)?;
        let mut checks = vec![];
        Cone::compute(&w.net, &r.terms, &mut checks);
        self.retain(r, &checks)
    }

    /// Filter by positional expressions required known at cursor (in proof
    /// state). May reorder rows.
    pub fn retain(&mut self, r: &Rel, pos: &[Tm]) -> Step<Rel> {
        let frame = r.frame.retain(&mut self.proof, pos);

        self.rel(frame, r.terms.clone())
    }

    /// High-level retain. See [Engine::locate] (especially beware known
    /// hypotheses). Useful with [Engine::focus].
    #[track_caller]
    pub fn filter(&mut self, r: &Rel, ts: &[Tm]) -> Step<Rel> {
        let pos = self.locate(r, ts)?;
        self.retain(r, &pos)
    }

    /// Equijoin, locating same keys on either side as [Engine::locate].
    /// Result columns those of R followed by those of S.
    #[track_caller]
    pub fn join(&mut self, r: &Rel, s: &Rel, keys: &[Tm]) -> Step<Rel> {
        let a = Tm::pack(&self.locate(r, keys)?);
        let b = Tm::pack(&self.locate(s, keys)?);
        self.eqjoin(r, s, a, b)
    }

    /// Positional join keys required known equal at cursors.
    #[track_caller]
    pub fn eqjoin(&mut self, r: &Rel, s: &Rel, a: Tm, b: Tm) -> Step<Rel> {
        self.bandjoin(r, s, a, a, b)
    }

    /// Interval join: match on low ≤ key ≤ high, positional expressions
    /// with both inequalities known (negated strict). Output columns as
    /// [Engine::join]. Sort order left row, then key, then right row.
    #[track_caller]
    pub fn bandjoin(&mut self, r: &Rel, s: &Rel, low: Tm, high: Tm, key: Tm) -> Step<Rel> {
        let frame = r
            .frame
            .bandjoin(&s.frame, &mut self.proof, low, high, key, self.max_rows)
            .expect("join too large");

        let mut terms = r.terms.clone();
        terms.extend(&s.terms);
        self.rel(frame, terms)
    }

    /// Record a branch fact (persistent in theory) already in proof state.
    /// In particular can activate a rule consequence here.
    #[track_caller]
    pub fn record(&mut self, t: Tm) -> Step {
        assert!(self.proof.knows(t));
        self.branch.push(t);
        self.world = None;
        self.alive()
    }

    /// Prove one branch contradictory; if returns, continue in the other.
    #[track_caller]
    pub fn branch(&mut self, t: Tm, hi: impl FnOnce(&mut Engine) -> Step) -> Step {
        if !self.proof.knows(t.not()) {
            let mut b = self.clone();
            b.proof.assume(t);
            let _ = b.record(t).and_then(|_| hi(&mut b));
            complete(&b.proof);
            self.proof.refute_more(&b.proof);
            self.choices = b.choices;
        }
        self.record(t.not())
    }

    /// Like [Engine::branch], filtering a relation (through [Engine::locate])
    /// on both sides.
    #[track_caller]
    pub fn partition(
        &mut self,
        r: &Rel,
        t: Tm,
        hi: impl FnOnce(&mut Engine, Rel) -> Step,
    ) -> Step<Rel> {
        let pos = self.locate(r, &[t])?[0];
        self.branch(t, |b| {
            let h = b.retain(r, &[pos])?;
            hi(b, h)
        })?;
        self.retain(r, &[pos.not()])
    }

    /// Learn a fact (recorded as branch fact) holding on the entire relation.
    #[track_caller]
    pub fn learn(&mut self, r: &Rel, t: Tm) -> Step {
        let pos = self.locate(r, &[t])?[0];
        if !self.proof.knows(t) {
            self.assert_pos(r, pos);
        }
        self.record(t)
    }

    /// Positional; puts fact in proof state but not branch/theory automatically.
    #[track_caller]
    pub fn assert_pos(&mut self, r: &Rel, pos: Tm) -> Tm {
        let x = r.frame.expr(&mut self.proof, pos);
        let m = frame::rows(r.n(), &[x]).pop().unwrap();
        if let Some(i) = (0..r.n()).find(|&i| m.word(i, 0) == 0) {
            panic!("row {i} not true");
        }
        self.proof.check_at(r.n(), r.frame.i(), &[], x);
        let t = r.at(pos);
        assert!(self.proof.knows(t));
        t
    }
}

mod interval;

mod dynamic;
mod project;

mod rank;
