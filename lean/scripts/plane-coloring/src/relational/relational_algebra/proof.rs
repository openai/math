//! Equational proof builder.
//!
//! The IR combines unary SIMD obligations (`Thm::check`) with symbolic
//! reasoning under a hypothetical counterexample. For convenience, routine
//! reasoning uses congruence closure + lightweight propagation. Like the
//! rest of this crate this is untrusted, merely constructing proof terms.
use super::*;
use std::collections::VecDeque;

fn zero() -> Tm {
    Tm::bool(false)
}
fn one() -> Tm {
    Tm::bool(true)
}

/// Closed universal theorem: if each hypothesis = 1 then conclusion = 1.
/// A proof request, actually checked only on export and Lean compilation.
#[derive(Clone, Copy, Debug, Hash, Eq, PartialEq, Ord, PartialOrd)]
pub struct Thm(u32);

/// Internal proof DAG node, establishing an equation under hypotheses.
#[derive(Clone, Copy, Debug, Hash, Eq, PartialEq, Ord, PartialOrd)]
struct Pf(u32);

#[derive(Hash, Eq, PartialEq)]
enum Step {
    Hyp,
    Refl,
    Symm(Pf),
    Trans(Pf, Pf),
    /// Vector of child equalities in node argument order.
    Congr(Vec<Pf>),
    /// Lean lemma in Step namespace.
    Call(&'static str, Vec<Arg>),
    /// Under extra hypothesis lhs = 1 derived 0 = 1; hence lhs = 0.
    Refute(Pf),
    Apply(Thm, Vec<Tm>, Vec<Pf>),
    Unfold(Table, Tm, Pf),
}
#[derive(Clone, Copy, Hash, Eq, PartialEq)]
enum Arg {
    Nat(usize),
    Term(Tm),
    Pr(Pf),
    TrueRefl,
    Col(Table),
    Sorted(Table),
    /// Unapplied theorem.
    Closed(Thm),
}
use Arg::*;

#[derive(Hash, Eq, PartialEq)]
struct Entry {
    lhs: Tm,
    rhs: Tm,
    step: Step,
}

#[derive(Hash, Eq, PartialEq)]
struct Theorem {
    hyps: Vec<Tm>,
    concl: Tm,
    how: How,
    vars: Vec<Tm>,
}

#[derive(Hash, Eq, PartialEq)]
enum How {
    Check(usize),
    Proof(Pf),
}

struct Store<T> {
    vec: Vec<Rc<T>>,
    map: HashMap<Rc<T>, u32>,
}
impl<T> Default for Store<T> {
    fn default() -> Self {
        Self { vec: vec![], map: HashMap::new() }
    }
}
impl<T: std::hash::Hash + Eq> Store<T> {
    fn add(&mut self, t: T) -> u32 {
        if let Some(&i) = self.map.get(&t) {
            return i;
        }
        let i = self.vec.len().try_into().unwrap();
        let t = Rc::new(t);
        self.vec.push(t.clone());
        self.map.insert(t, i);
        i
    }
}

thread_local! {
    static THM: RefCell<Store<Theorem>> = RefCell::default();
    static PF: RefCell<Store<Entry>> = RefCell::default();
}

impl Thm {
    fn get(self) -> Rc<Theorem> {
        THM.with_borrow(|s| s.vec[self.0 as usize].clone())
    }
    pub fn hyps(self) -> Vec<Tm> {
        self.get().hyps.clone()
    }
    pub fn concl(self) -> Tm {
        self.get().concl
    }

    fn make(hyps: Vec<Tm>, concl: Tm, how: How) -> Self {
        let roots = hyps.iter().copied().chain([concl]);
        for x in roots.clone() {
            assert_eq!(x.w(), 1);
        }
        let mut vars: Vec<_> = Tm::postorder(roots)
            .into_iter()
            .filter(|t| matches!(t.node(), Node::Var(..)))
            .collect();
        // Index first.
        vars.sort_by_key(|t| match t.node() {
            Node::Var(w, i) => (i, w),
            _ => unreachable!(),
        });
        Thm(THM.with_borrow_mut(|s| s.add(Theorem { hyps, concl, how, vars })))
    }

    /// Universal unary check. **Prepends** hypothesis i.below(n); only
    /// variable may be i = Tm::index(n). Actually checked only in Lean.
    pub fn check(n: usize, hyps: &[Tm], concl: Tm) -> Self {
        fn gate(hs: &[Tm]) -> (Tm, Pf) {
            if hs.len() == 1 {
                return (hs[0], Pf::new(hs[0], one(), Step::Hyp));
            }
            let (l, r) = hs.split_at(hs.len() / 2);
            let (x, p) = gate(l);
            let (y, q) = gate(r);
            let z = x.and(y);
            (z, Pf::call(z, one(), "andIntro", vec![Term(x), Term(y), Pr(p), Pr(q)]))
        }

        let i = Tm::index(n);
        let h = i.below(n);
        if hyps.is_empty() {
            let t = Self::make(vec![h], concl, How::Check(n));
            assert_eq!(t.get().vars, [i]);
            return t;
        }
        let (g, q) = gate(hyps);
        let imp = g.not().or(concl);
        let t = Self::check(n, &[], imp);
        let hpf = Pf::new(h, one(), Step::Hyp);
        let p = Pf::new(imp, one(), Step::Apply(t, vec![i], vec![hpf]));
        let r = Pf::call(concl, one(), "impElim", vec![Term(g), Term(concl), Pr(p), Pr(q)]);
        let mut hs = vec![h];
        hs.extend(hyps);
        let t = Self::make(hs, concl, How::Proof(r));
        assert_eq!(t.get().vars, [i]);
        t
    }
}

impl Pf {
    fn id(self) -> usize {
        self.0 as usize
    }
    fn get(self) -> Rc<Entry> {
        PF.with_borrow(|s| s.vec[self.id()].clone())
    }
    fn new(lhs: Tm, rhs: Tm, step: Step) -> Pf {
        assert_eq!(lhs.w(), rhs.w());
        Pf(PF.with_borrow_mut(|s| s.add(Entry { lhs, rhs, step })))
    }
    fn refl(x: Tm) -> Self {
        Self::new(x, x, Step::Refl)
    }
    fn symm(self) -> Self {
        let a = self.get();
        if let Step::Symm(p) = a.step {
            return p;
        }
        if a.lhs == a.rhs {
            return self;
        }
        Self::new(a.rhs, a.lhs, Step::Symm(self))
    }
    fn trans(self, q: Pf) -> Self {
        let (a, b) = (self.get(), q.get());
        assert_eq!(a.rhs, b.lhs);
        if a.lhs == a.rhs {
            return q;
        }
        if b.lhs == b.rhs {
            return self;
        }
        if a.lhs == b.rhs {
            return Pf::refl(a.lhs);
        }
        Self::new(a.lhs, b.rhs, Step::Trans(self, q))
    }
    fn call(x: Tm, y: Tm, name: &'static str, args: Vec<Arg>) -> Self {
        Self::new(x, y, Step::Call(name, args))
    }
}

/// Congruence closure proof context.
///
/// Terms touched (including proper subterms) participate in reasoning.
/// Saturates after every call; so even asking a yes/no question can add
/// knowledge by introducing terms. Closure guarantees on touched terms:
/// * congruence;
/// * width-zero values unique;
/// * scalar ops except row/rank evaluable when operands known literals;
/// * width-one And, Or, Not: constant propagation (unit rules forward
///   and backward);
/// * Eq: result one iff operands equal;
/// * Mux: if condition known literal then result equals selected branch.
///
/// Not complete (e.g. Eq result zero does not propagate back). Once
/// contradiction, everything follows; DSU root queries then unspecified.
#[derive(Clone, Default)]
pub struct Proof {
    hyps: Vec<Tm>,
    merges: Vec<(Tm, Tm)>,
    dsu: HashMap<Tm, State>,
    sigs: HashMap<Node, Tm>,
    queue: VecDeque<Tm>,
    trail: trail::Trail,
    contra: Option<Pf>, // 0=1
}

mod trail;

#[derive(Clone)]
struct State {
    queued: bool,
    link: Option<(Tm, Pf)>,
    class: Class, // used only at root
}
#[derive(Clone, Default)]
struct Class {
    literal: Option<Tm>,
    members: Vec<Tm>,
    parents: Vec<Tm>,
}

impl Proof {
    pub fn new(hyps: &[Tm]) -> Self {
        let mut p = Self::default();
        for &h in hyps {
            p.assume(h);
        }
        p
    }
    pub fn hyps(&self) -> &[Tm] {
        &self.hyps
    }

    pub fn contradiction(&self) -> bool {
        self.contra.is_some()
    }

    pub fn assume(&mut self, h: Tm) {
        self.hyps.push(h);
        self.add(Pf::new(h, one(), Step::Hyp));
    }

    /// Learn `h = 0` by refuting a branch with the extra hypothesis `h`.
    pub fn refute(&mut self, branch: &Proof) {
        let (&h, hs) = branch.hyps().split_last().unwrap();
        assert_eq!(hs, self.hyps());
        self.add(Pf::new(h, zero(), Step::Refute(branch.contra.unwrap())));
    }

    /// Prove an already known consequence.
    pub fn prove(&mut self, concl: Tm) -> Thm {
        assert!(self.knows(concl));
        Thm::make(self.hyps.clone(), concl, How::Proof(self.explain(concl, one())))
    }

    /// Learn instantiated conclusion; requires instantiated hypotheses known.
    /// Returns instantiated conclusion.
    pub fn learn(&mut self, t: Thm, vars: impl FnMut(Tm) -> Tm) -> Tm {
        let th = t.get();
        let mut s = Tm::subst_fn(vars);
        let args = th.vars.iter().map(|&x| s(x)).collect();
        let hyps: Vec<_> = th.hyps.iter().map(|&h| s(h)).collect();
        let c = s(th.concl);
        self.ensure(one());
        self.ensure(c);
        for &h in &hyps {
            self.ensure(h);
        }
        self.close();
        let ps = hyps.iter().map(|&h| self.explain(h, one())).collect();
        self.add(Pf::new(c, one(), Step::Apply(t, args, ps)));
        c
    }

    /// Convenience for learning an instance at idx of a unary check.
    pub fn check_at(&mut self, n: usize, idx: Tm, hyps: &[Tm], concl: Tm) -> Tm {
        self.learn(Thm::check(n, hyps, concl), |_| idx)
    }

    /// Learn x.ult(x) = false.
    pub fn ult_self(&mut self, x: Tm) {
        self.add(Pf::call(x.ult(x), zero(), "ultSelf", vec![Nat(x.w()), Term(x)]));
    }

    pub fn knows(&mut self, t: Tm) -> bool {
        self.equal(t, one())
    }
    pub fn equal(&mut self, x: Tm, y: Tm) -> bool {
        assert_eq!(x.w(), y.w());
        self.ensure(x);
        self.ensure(y);
        self.close();
        self.same(x, y)
    }

    pub fn root(&mut self, t: Tm) -> Tm {
        self.ensure(t);
        self.close();
        self.find(t)
    }
    /// Known literal if any (after contradiction unspecified).
    pub fn literal(&mut self, t: Tm) -> Option<Tm> {
        self.root(t);
        self.lit(t)
    }
    /// Append-only log of root merges (loser, winner).
    /// Branch calls via `disprove`/`cases` have scoped logs: positions
    /// established in a branch valid only during that branch.
    pub fn merges(&self) -> &[(Tm, Tm)] {
        &self.merges
    }

    fn add(&mut self, p: Pf) {
        self.join(p);
        self.close();
    }

    fn find(&self, mut x: Tm) -> Tm {
        while let Some((y, _)) = self.dsu[&x].link {
            x = y;
        }
        x
    }
    fn same(&self, x: Tm, y: Tm) -> bool {
        self.contradiction() || self.find(x) == self.find(y)
    }
    fn lit(&self, x: Tm) -> Option<Tm> {
        self.dsu[&self.find(x)].class.literal
    }

    fn ensure(&mut self, t: Tm) {
        if self.dsu.contains_key(&t) {
            return;
        }
        let n = t.node();
        let literal = matches!(n, Node::Lit(..)).then_some(t);
        n.map(|x| {
            self.ensure(x);
            let r = self.find(x);
            self.dsu.get_mut(&r).unwrap().class.parents.push(t);
            self.trail.edge(r);
        });
        let class = Class { literal, members: vec![t], parents: vec![] };
        self.dsu.insert(t, State { queued: true, link: None, class });
        self.trail.term(t);
        self.queue.push_back(t);
    }

    fn path(&self, mut x: Tm) -> (Tm, Vec<Pf>) {
        let mut path = vec![];
        while let Some((y, p)) = self.dsu[&x].link {
            path.push(p);
            x = y;
        }
        (x, path)
    }
    fn explain(&self, x: Tm, y: Tm) -> Pf {
        if x == y {
            return Pf::refl(x);
        }
        let ((a, mut l), (b, mut r)) = (self.path(x), self.path(y));
        if a != b {
            let p = self.contra.unwrap_or_else(|| panic!("equality unknown: {x:?} = {y:?}"));
            return Pf::call(x, y, "absurdEq", vec![Nat(x.w()), Term(x), Term(y), Pr(p)]);
        }
        while !l.is_empty() && l.last() == r.last() {
            l.pop();
            r.pop();
        }
        l.into_iter().chain(r.into_iter().rev().map(Pf::symm)).reduce(Pf::trans).unwrap()
    }

    fn join(&mut self, p: Pf) {
        let (x, y) = (p.get().lhs, p.get().rhs);
        self.ensure(x);
        self.ensure(y);
        let (a, b) = (self.find(x), self.find(y));
        if a == b || self.contradiction() {
            return;
        }
        if let (Some(u), Some(v)) = (self.lit(a), self.lit(b)) {
            let uv = self.explain(u, x).trans(p).trans(self.explain(y, v));
            let args = vec![Nat(u.w()), Term(u), Term(v), TrueRefl, Pr(uv)];
            self.contra = Some(Pf::call(zero(), one(), "litConflict", args));
            return;
        }
        let ab = self.explain(a, x).trans(p).trans(self.explain(y, b));
        if self.dsu[&a].class.members.len() <= self.dsu[&b].class.members.len() {
            self.link(a, b, ab);
        } else {
            self.link(b, a, ab.symm());
        }
    }

    fn enqueue(&mut self, t: Tm) {
        let s = self.dsu.get_mut(&t).unwrap();
        if !s.queued {
            s.queued = true;
            self.queue.push_back(t);
        }
    }

    fn link(&mut self, a: Tm, b: Tm, p: Pf) {
        let s = self.dsu.get_mut(&a).unwrap();
        s.link = Some((b, p));
        let loser = std::mem::take(&mut s.class);
        let mut winner = std::mem::take(&mut self.dsu.get_mut(&b).unwrap().class);

        // Parents of loser need signature refresh and propagation (small-to-large).
        // On newly learning a constant also requeue all affected terms.
        for &t in &loser.parents {
            self.enqueue(t);
        }
        if loser.literal.is_some() {
            for &t in winner.members.iter().chain(&winner.parents) {
                self.enqueue(t);
            }
        }
        if winner.literal.is_some() {
            for &t in &loser.members {
                self.enqueue(t);
            }
        }

        self.trail.link(&loser);
        winner.literal = winner.literal.or(loser.literal);
        winner.members.extend(loser.members);
        winner.parents.extend(loser.parents);
        self.dsu.get_mut(&b).unwrap().class = winner;
        self.merges.push((a, b));
    }

    fn congr(&self, x: Tm, y: Tm) -> Pf {
        if x == y {
            return Pf::refl(x);
        }
        let mut kids = vec![];
        y.node().map(|c| kids.push(c));
        let mut kids = kids.into_iter();
        let mut ps = vec![];
        x.node().map(|a| ps.push(self.explain(a, kids.next().unwrap())));
        Pf::new(x, y, Step::Congr(ps))
    }

    fn close(&mut self) {
        while !self.contradiction() {
            let Some(t) = self.queue.pop_front() else {
                break;
            };
            self.dsu.get_mut(&t).unwrap().queued = false;
            let sig = t.node().map(|x| self.find(x));
            if let Some(&s) = self.sigs.get(&sig) {
                if !self.same(t, s) {
                    self.join(self.congr(t, s));
                }
            } else {
                self.sigs.insert(sig, t);
                self.trail.sig(t);
            }
            if t.w() == 0 && self.lit(t).is_none() {
                self.join(Pf::call(t, Tm::zero(0), "widthZero", vec![Term(t)]));
            }
            self.fold(t);
            self.propagate(t);
        }
        for t in self.queue.drain(..) {
            self.dsu.get_mut(&t).unwrap().queued = false;
        }
    }

    fn fold(&mut self, t: Tm) {
        if matches!(
            t.node(),
            Node::Lit(..) | Node::Var(..) | Node::Row(..) | Node::Rank(..) | Node::Call(..)
        ) {
            return;
        }
        let Ok(n) = t.node().try_map(|x| self.lit(x).ok_or(())) else {
            return;
        };
        let a = n.tm();
        let k = a.eval(|_| unreachable!());
        let b = Tm::lit(k);
        if self.lit(t) == Some(b) {
            return;
        }
        let red = literal_fold(a, b);
        self.join(self.congr(t, a).trans(red));
    }

    fn bool(&self, x: Tm) -> Option<bool> {
        self.lit(x).map(|t| t == one())
    }

    fn propagate(&mut self, t: Tm) {
        match t.node() {
            Node::Eq(x, y) => {
                if self.same(x, y) {
                    if self.bool(t) != Some(true) {
                        let args = vec![Nat(x.w()), Term(x), Term(y), Pr(self.explain(x, y))];
                        self.join(Pf::call(t, one(), "eqIntro", args));
                    }
                } else if self.bool(t) == Some(true) {
                    let args = vec![Nat(x.w()), Term(x), Term(y), Pr(self.explain(t, one()))];
                    self.join(Pf::call(x, y, "eqElim", args));
                }
            }
            Node::Mux(c, x, y) => {
                if let Some(b) = self.bool(c) {
                    let (u, name) = if b { (x, "mux1") } else { (y, "mux0") };
                    if !self.same(t, u) {
                        let p = self.explain(c, Tm::bool(b));
                        let args = vec![Nat(t.w()), Term(c), Term(x), Term(y), Pr(p)];
                        self.join(Pf::call(t, u, name, args));
                    }
                }
            }
            Node::Not(x) if t.w() == 1 && self.bool(x).is_none() => {
                if let Some(b) = self.bool(t) {
                    let args = vec![Term(x), Pr(self.explain(t, Tm::bool(b)))];
                    self.join(Pf::call(x, Tm::bool(!b), if b { "not1" } else { "not0" }, args));
                }
            }
            Node::And(x, y) if t.w() == 1 => self.bool_bin(t, x, y, true),
            Node::Or(x, y) if t.w() == 1 => self.bool_bin(t, x, y, false),
            _ => {}
        }
    }

    // A Boolean And/Or result is neutral iff both arguments are.
    fn bool_bin(&mut self, t: Tm, x: Tm, y: Tm, and: bool) {
        let neutral = Tm::bool(and);
        if self.lit(t) == Some(neutral) {
            let p = self.explain(t, neutral);
            let (l, r) = if and { ("andLeft", "andRight") } else { ("orLeft", "orRight") };
            for (a, name) in [(x, l), (y, r)] {
                if !self.same(a, neutral) {
                    self.join(Pf::call(a, neutral, name, vec![Term(x), Term(y), Pr(p)]));
                }
            }
        } else if let Some(b) = self.bool(x) {
            let name = if and {
                if b { "andL1" } else { "andL0" }
            } else if b {
                "orL1"
            } else {
                "orL0"
            };
            let rhs = if b == and { y } else { x };
            if !self.same(t, rhs) {
                let p = self.explain(x, Tm::bool(b));
                self.join(Pf::call(t, rhs, name, vec![Term(x), Term(y), Pr(p)]));
            }
        } else if let Some(b) = self.bool(y) {
            let name = if and {
                if b { "andR1" } else { "andR0" }
            } else if b {
                "orR1"
            } else {
                "orR0"
            };
            let rhs = if b == and { x } else { y };
            if !self.same(t, rhs) {
                let p = self.explain(y, Tm::bool(b));
                self.join(Pf::call(t, rhs, name, vec![Term(x), Term(y), Pr(p)]));
            }
        }
    }
}

fn literal_fold(a: Tm, b: Tm) -> Pf {
    if let Node::Shl(x, y) | Node::Lshr(x, y) = a.node() {
        let Node::Lit(k) = y.node() else { unreachable!() };
        if k.as_usize().unwrap_or(usize::MAX) >= a.w() {
            let name = if matches!(a.node(), Node::Shl(..)) { "shlBig" } else { "lshrBig" };
            return Pf::call(a, b, name, vec![Nat(a.w()), Nat(y.w()), Term(x), Term(y), TrueRefl]);
        }
    }
    Pf::call(a, b, "litFold", vec![Nat(a.w()), Term(a), Term(b), TrueRefl])
}

// Bit-slice primitives. These add equations to the e-graph; no checks
// over table rows.
impl Proof {
    /// x = extract high ++ extract low, low width k <= x.w().
    pub fn split(&mut self, x: Tm, k: usize) {
        assert!(k <= x.w());
        let h = x.w() - k;
        let rhs = x.extract(k, h).app(x.extract(0, k));
        self.add(Pf::call(x, rhs, "split", vec![Nat(h), Nat(k), Term(x)]));
    }

    /// x = high ++ (middle ++ low); extracts at start+len, start, 0.
    pub fn split3(&mut self, x: Tm, start: usize, len: usize) {
        assert!(start + len <= x.w());
        let h = x.w() - (start + len);
        let rhs = x.extract(start + len, h).app(x.extract(start, len).app(x.extract(0, start)));
        self.add(Pf::call(x, rhs, "split3", vec![Nat(h), Nat(len), Nat(start), Term(x)]));
    }

    /// Exact high and low extracts of h ++ l equal h and l.
    pub fn project(&mut self, h: Tm, l: Tm) {
        let t = h.app(l);
        let args = vec![Nat(h.w()), Nat(l.w()), Term(h), Term(l)];
        self.add(Pf::call(t.extract(l.w(), h.w()), h, "projHigh", args.clone()));
        self.add(Pf::call(t.extract(0, l.w()), l, "projLow", args));
    }

    pub fn assoc(&mut self, h: Tm, m: Tm, l: Tm) {
        self.add(Pf::call(
            h.app(m).app(l),
            h.app(m.app(l)),
            "assoc",
            vec![Nat(h.w()), Nat(m.w()), Nat(l.w()), Term(h), Term(m), Term(l)],
        ));
    }

    /// Appending zero-bit literal on either side is identity.
    pub fn empty_app(&mut self, x: Tm) {
        let e = Tm::zero(0);
        let args = vec![Nat(x.w()), Term(x)];
        self.add(Pf::call(x.app(e), x, "emptyLow", args.clone()));
        self.add(Pf::call(e.app(x), x, "emptyHigh", args));
    }

    pub fn extract_full(&mut self, x: Tm) {
        self.add(Pf::call(x.extract(0, x.w()), x, "extractFull", vec![Nat(x.w()), Term(x)]));
    }

    /// Reduce out-of-bounds extract: to zero if start >= width,
    /// else to zero ++ valid suffix extract. Requires start+len >= width.
    pub fn extract_oob(&mut self, x: Tm, start: usize, len: usize) {
        let t = x.extract(start, len);
        if start >= x.w() {
            let args = vec![Nat(x.w()), Nat(start), Nat(len), Term(x), TrueRefl];
            self.add(Pf::call(t, Tm::zero(len), "extractFar", args));
        } else {
            let k = x.w() - start;
            assert!(k <= len);
            let z = len - k;
            let rhs = Tm::zero(z).app(x.extract(start, k));
            self.add(Pf::call(t, rhs, "extractPad", vec![Nat(start), Nat(k), Nat(z), Term(x)]));
        }
    }

    /// Given !(x < start) and x < start+len on x's width, return
    /// i with i.below(len); learn resize(i) + start = x.
    pub fn local_index(&mut self, x: Tm, start: usize, len: usize) -> Tm {
        let stop = start.checked_add(len).unwrap();
        let (w, k) = (x.w(), bits(len));
        assert!(bits(stop) <= w);
        let a = Tm::nat(w, start);
        let lo = x.ult(a).not();
        let hi = x.ult(Tm::nat(w, stop));
        assert!(self.knows(lo) && self.knows(hi));

        let i = x.sub(a).resize(k);
        let h = i.below(len).and(i.resize(w).add(a).eqb(x));
        self.add(Pf::call(
            h,
            one(),
            "localIndex",
            vec![
                Nat(w),
                Nat(k),
                Nat(start),
                Nat(stop),
                Nat(len),
                Term(x),
                TrueRefl,
                Pr(self.explain(lo, one())),
                Pr(self.explain(hi, one())),
            ],
        ));
        i
    }

    /// Resize into index width. If n fits in x.w(), requires known
    /// x.ult(literal n). Returns i=x.resize(bits(n)), learns i.below(n)
    /// and i.resize(x.w())=x.
    pub fn bound(&mut self, x: Tm, n: usize) -> Tm {
        let k = bits(n);
        let i = x.resize(k);
        let mut args = vec![Nat(x.w()), Nat(k), Nat(n), Term(x), TrueRefl];
        let (bound, back) = if k <= x.w() {
            let h = x.ult(Tm::nat(x.w(), n));
            assert!(self.knows(h));
            args.push(Pr(self.explain(h, one())));
            ("bound", "boundBack")
        } else {
            args.push(TrueRefl);
            ("boundAny", "boundBackAny")
        };
        self.add(Pf::call(i.below(n), one(), bound, args.clone()));
        self.add(Pf::call(i.resize(x.w()), x, back, args));
        i
    }
}

impl Proof {
    /// Learn t.row(i) = substituted body for a map. Requires i.below(t.n()).
    /// Returns substituted body.
    pub fn unfold(&mut self, t: Table, i: Tm) -> Tm {
        let Source::Map(body) = t.source() else { panic!("not map") };
        let rhs = body.at(i);
        let h = i.below(t.n());
        assert!(self.knows(h));
        self.add(Pf::new(t.row(i), rhs, Step::Unfold(t, i, self.explain(h, one()))));
        rhs
    }
}

pub(crate) mod export;
mod inverse;
pub(crate) mod join;
mod mask;
mod transpose;

impl Pf {
    fn postorder(self) -> Vec<Pf> {
        let mut out = vec![];
        let mut seen = HashSet::new();
        let mut stack = vec![(self, false)];
        while let Some((p, done)) = stack.pop() {
            if done {
                out.push(p);
            } else if seen.insert(p) {
                stack.push((p, true));
                p.get().step.for_deps(|q| stack.push((q, false)));
            }
        }
        out
    }
}

impl Thm {
    /// Drop some unused hypotheses (result hypotheses a subsequence).
    pub fn trim_hyps(self) -> Self {
        let th = self.get();
        let How::Proof(p) = th.how else {
            return self;
        };
        let mut used = HashSet::new();
        for q in p.postorder() {
            let e = q.get();
            if matches!(e.step, Step::Hyp) {
                used.insert(e.lhs);
            }
        }
        let hs = th.hyps.iter().copied().filter(|h| used.remove(h)).collect();
        Thm::make(hs, th.concl, How::Proof(p))
    }
}

impl Step {
    fn for_deps(&self, mut f: impl FnMut(Pf)) {
        match self {
            Step::Hyp | Step::Refl => {}
            Step::Symm(q) | Step::Refute(q) | Step::Unfold(_, _, q) => f(*q),
            Step::Trans(q, r) => {
                f(*q);
                f(*r);
            }
            Step::Congr(v) | Step::Apply(_, _, v) => {
                for q in v {
                    f(*q);
                }
            }
            Step::Call(_, args) => {
                for a in args {
                    if let Pr(q) = a {
                        f(*q);
                    }
                }
            }
        }
    }
}
mod order;
