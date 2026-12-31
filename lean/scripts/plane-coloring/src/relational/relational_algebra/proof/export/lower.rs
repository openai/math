//! Reachability and pointwise lowering.
use super::*;

thread_local! {
    static TABLE: RefCell<HashMap<Table,Col>> = RefCell::default();
    static TERM: RefCell<HashMap<(Tm,usize),Col>> = RefCell::default();
}

impl Table {
    /// Raw semantics used when emitting scalar table references.
    pub fn col(self) -> Col {
        if let Some(c) = TABLE.with_borrow(|m| m.get(&self).copied()) {
            return c;
        }
        let c = match self.source() {
            Source::Lit(d) => Col::sparse(d),
            Source::Input(d) => Col::packed(d, true),
            Source::Map(t) => t.unary(self.n()),
        };
        TABLE.with_borrow_mut(|m| m.insert(self, c));
        c
    }

    pub(super) fn body(self) -> Tm {
        let Source::Map(body) = self.source() else { panic!("not map") };
        body
    }
}

impl Tm {
    /// Raw semantics when evaluated in a unary check/map. Only variable
    /// may be Tm::index(n).
    pub fn unary(self, n: usize) -> Col {
        if let Some(c) = TERM.with_borrow(|m| m.get(&(self, n)).copied()) {
            return c;
        }
        use Node::*;
        use col::Op;
        let c = match self.node().map(|x| x.unary(n)) {
            Var(w, _) => {
                assert_eq!(self, Tm::index(n));
                Op::Index(n, w)
            }
            Lit(v) => Op::Lit(n, v),
            Row(t, i) => Op::Lookup(t.col(), i),
            Call(..) => panic!("offline-only External cannot be exported"),
            Rank(t, k) => Op::Rank(t.bits(), t.col(), k),
            Extract(s, l, x) => Op::Extract(s, l, x),
            Mux(c, x, y) => Op::Mux(c, x, y),
            Not(x) => Op::Not(x),
            App(x, y) => Op::App(x, y),
            And(x, y) => Op::And(x, y),
            Or(x, y) => Op::Or(x, y),
            Xor(x, y) => Op::Xor(x, y),
            Eq(x, y) => Op::Eq(x, y),
            Ult(x, y) => Op::Ult(x, y),
            Add(x, y) => Op::Add(x, y),
            Sub(x, y) => Op::Sub(x, y),
            Mul(x, y) => Op::Mul(x, y),
            Udiv(x, y) => Op::Udiv(x, y),
            Umod(x, y) => Op::Umod(x, y),
            Shl(x, y) => Op::Shl(x, y),
            Lshr(x, y) => Op::Lshr(x, y),
        }
        .col();
        TERM.with_borrow_mut(|m| m.insert((self, n), c));
        c
    }
}

impl Thm {
    /// For a direct unary check, returns domain n.
    pub fn check_size(self) -> Option<usize> {
        if let How::Check(n) = self.get().how { Some(n) } else { None }
    }
}

enum Item {
    Pf(Pf),
    Thm(Thm),
}

#[derive(Default)]
struct Reach {
    terms: HashSet<Tm>,
    tables: HashSet<Table>,
    pfs: HashSet<Pf>,
    thms: HashSet<Thm>,
    bridges: HashSet<(Tm, usize)>,
    checks: HashSet<Thm>,
    sorted: HashSet<Table>,
    unfolds: HashSet<Table>,
    stack: Vec<Item>,
}

impl Reach {
    fn term(&mut self, t: Tm) {
        if self.terms.insert(t) {
            let node = t.node();
            if let Node::Row(f, _) | Node::Rank(f, _) = node {
                self.tables.insert(f);
            }
            node.map(|x| self.term(x));
        }
    }

    fn bridge(&mut self, t: Tm, n: usize) {
        if self.bridges.insert((t, n)) {
            self.term(t);
            t.node().map(|x| self.bridge(x, n));
        }
    }

    fn pf(&mut self, p: Pf) {
        if !self.pfs.insert(p) {
            return;
        }
        let e = p.get();
        e.step.for_deps(|q| self.stack.push(Item::Pf(q)));
        e.for_terms(|t| self.term(t));
        match &e.step {
            Step::Apply(th, _, _) => self.stack.push(Item::Thm(*th)),
            Step::Unfold(f, _, _) => {
                if self.unfolds.insert(*f) {
                    self.tables.insert(*f);
                    self.bridge(f.body(), f.n());
                }
            }
            Step::Call(_, args) => {
                for arg in args {
                    match arg {
                        Arg::Col(f) => {
                            self.tables.insert(*f);
                        }
                        Arg::Closed(th) => self.stack.push(Item::Thm(*th)),
                        Arg::Sorted(f) => {
                            self.tables.insert(*f);
                            self.sorted.insert(*f);
                        }
                        Nat(_) | Term(_) | Pr(_) | TrueRefl => {}
                    }
                }
            }
            Step::Hyp
            | Step::Refl
            | Step::Symm(_)
            | Step::Trans(..)
            | Step::Congr(_)
            | Step::Refute(_) => {}
        }
    }

    fn thm(&mut self, th: Thm) {
        if !self.thms.insert(th) {
            return;
        }
        let e = th.get();
        e.for_terms(|t| self.term(t));
        match e.how {
            How::Check(n) => {
                self.checks.insert(th);
                self.bridge(e.concl, n);
            }
            How::Proof(p) => self.stack.push(Item::Pf(p)),
        }
    }

    fn from(roots: &Roots) -> Self {
        let mut s = Self::default();
        s.tables.extend(&roots.tables);
        for &t in &roots.terms {
            s.term(t);
        }
        s.stack.extend(roots.thms.iter().copied().map(Item::Thm));
        while let Some(i) = s.stack.pop() {
            match i {
                Item::Pf(p) => s.pf(p),
                Item::Thm(th) => s.thm(th),
            }
        }
        s
    }
}

impl Entry {
    pub(super) fn for_terms(&self, mut f: impl FnMut(Tm)) {
        f(self.lhs);
        f(self.rhs);
        match &self.step {
            Step::Apply(_, ts, _) => ts.iter().copied().for_each(f),
            Step::Unfold(_, i, _) => f(*i),
            Step::Call(_, args) => {
                for arg in args {
                    if let Term(t) = arg {
                        f(*t);
                    }
                }
            }
            Step::Hyp
            | Step::Refl
            | Step::Symm(_)
            | Step::Trans(..)
            | Step::Congr(_)
            | Step::Refute(_) => {}
        }
    }
}

impl Theorem {
    pub(super) fn for_terms(&self, mut f: impl FnMut(Tm)) {
        f(self.concl);
        self.hyps.iter().copied().for_each(f);
    }
}

#[derive(Default)]
struct ColReach {
    proofs: HashSet<col::Proof>,
    backend: HashSet<Goal>,
    cols: HashSet<Col>,
}
impl ColReach {
    fn visit(&mut self, mut stack: Vec<col::Proof>) {
        use col::{Arg, Step};
        while let Some(p) = stack.pop() {
            if !self.proofs.insert(p) {
                continue;
            }
            match p.step() {
                Step::Run(g) => {
                    self.backend.insert(g);
                    self.cols.insert(g.col());
                }
                Step::Call(_, args) => {
                    for a in args {
                        match a {
                            Arg::Col(c) => {
                                self.cols.insert(c);
                            }
                            Arg::Pr(q) => stack.push(q),
                            Arg::Nat(_) | Arg::Large(_) | Arg::TrueRefl => {}
                        }
                    }
                }
                Step::AsSame(a, b, q) => {
                    self.cols.insert(a);
                    self.cols.insert(b);
                    stack.push(q);
                }
                Step::AsGoal(g, q) => {
                    self.cols.insert(g.col());
                    stack.push(q);
                }
            }
        }
    }
}

fn vec<T: Ord>(s: HashSet<T>) -> Vec<T> {
    let mut out: Vec<_> = s.into_iter().collect();
    out.sort_unstable();
    out
}

impl Roots {
    /// Compute reachable proof DAG and lower unary checks to backend
    /// goals. Optionally run column optimizations (default for export).
    pub fn compile(&self, cfg: Option<&col::optim::Config>) -> Compiled {
        let s = Reach::from(self);
        let terms = vec(s.terms);
        let tables = vec(s.tables);
        let pfs = vec(s.pfs);
        let thms = vec(s.thms);
        let bridges = vec(s.bridges);
        let checks = vec(s.checks);
        let sorted = vec(s.sorted);
        let unfolds = vec(s.unfolds);

        let mut c = ColReach::default();
        c.cols.extend(tables.iter().map(|f| f.col()));
        c.cols.extend(bridges.iter().map(|&(t, n)| t.unary(n)));

        let mut gs: Vec<_> = checks
            .iter()
            .map(|th| Goal::All(th.concl().unary(th.check_size().unwrap())))
            .chain(sorted.iter().map(|f| Goal::Sorted(f.col())))
            .collect();
        gs.sort_unstable();
        gs.dedup();

        let ps = match cfg {
            None => gs.iter().map(|g| g.run()).collect(),
            Some(cfg) => col::optim::optimize(&gs, cfg),
        };
        assert_eq!(gs.len(), ps.len());
        c.visit(ps.clone());
        let goals = gs.into_iter().zip(ps).collect();

        let backend = vec(c.backend);
        let proofs = vec(c.proofs);
        let mut cols = Col::postorder(c.cols);
        cols.sort_unstable();

        Compiled {
            roots: self.clone(),
            terms,
            tables,
            pfs,
            thms,
            bridges,
            checks,
            sorted,
            unfolds,
            goals,
            backend,
            proofs,
            cols,
        }
    }
}
