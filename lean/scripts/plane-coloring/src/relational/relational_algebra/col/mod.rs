//! Use vertical bit-vector operations to evaluate packed columns. Each rewrite records a proof
//! that transfers a goal to the new computation.
use super::{Bv, Column, HashMap, HashSet, Rc, RefCell};

mod cost;
pub mod optim;
mod sparse;
pub use cost::{BackendConfig, Cost};

#[derive(Clone, Copy, Debug, Hash, Eq, PartialEq, Ord, PartialOrd)]
pub struct Col(u32);

/// A data column; see Col::data.
#[derive(Clone, Copy, Debug, Hash, Eq, PartialEq, Ord, PartialOrd)]
pub struct Data(u32);

#[derive(Clone, Debug, Hash, Eq, PartialEq, Ord, PartialOrd)]
pub enum Op {
    Data(Data),
    Index(usize, usize), // n,w
    Lit(usize, Bv),      // n,literal
    Cat(Col, Col),
    Drop(usize, usize, Col), // offset,count,source
    Lookup(Col, Col),
    Rank(usize, Col, Col), // output width, table, key
    App(Col, Col),
    Extract(usize, usize, Col),
    Mux(Col, Col, Col),
    Not(Col),
    And(Col, Col),
    Or(Col, Col),
    Xor(Col, Col),
    Eq(Col, Col),
    Ult(Col, Col),
    Add(Col, Col),
    Sub(Col, Col),
    Mul(Col, Col),
    Udiv(Col, Col),
    Umod(Col, Col),
    Shl(Col, Col),
    Lshr(Col, Col),
}

#[derive(Default)]
struct Store {
    cols: Vec<(Op, usize, usize)>,
    intern: HashMap<Op, Col>,
    data: Vec<Source>,
    proofs: Vec<Rc<Step>>,
    proof_ids: HashMap<Rc<Step>, Proof>,
}

thread_local! { static STORE: RefCell<Store> = RefCell::default(); }

#[derive(Clone)]
struct Source {
    base: Rc<Column>,
    start: usize, // first bit in each row
    w: usize,
    one: bool,
}

impl Data {
    fn source(self) -> Source {
        STORE.with_borrow(|s| s.data[self.0 as usize].clone())
    }

    pub fn n(self) -> usize {
        self.source().base.len()
    }
    pub fn w(self) -> usize {
        self.source().w
    }
    /// Base and (offset, width) within each row.
    pub fn view(self) -> (Rc<Column>, usize, usize) {
        let s = self.source();
        (s.base, s.start, s.w)
    }

    /// Enforce exact one-chunk representation for small external inputs?
    pub fn one_chunk(self) -> bool {
        self.source().one
    }
}

impl Col {
    pub fn id(self) -> usize {
        self.0 as usize
    }
    pub fn op(self) -> Op {
        STORE.with_borrow(|s| s.cols[self.id()].0.clone())
    }
    pub fn n(self) -> usize {
        STORE.with_borrow(|s| s.cols[self.id()].1)
    }
    pub fn w(self) -> usize {
        STORE.with_borrow(|s| s.cols[self.id()].2)
    }

    /// Fresh data node.
    pub fn data(column: impl Into<Rc<Column>>) -> Self {
        Self::packed(column.into(), false)
    }
    pub(crate) fn packed(column: Rc<Column>, one_chunk: bool) -> Self {
        Self::source(Source { start: 0, w: column.w(), base: column, one: one_chunk })
    }
    fn source(src: Source) -> Self {
        let d = STORE.with_borrow_mut(|s| {
            let d = Data(s.data.len().try_into().unwrap());
            s.data.push(src);
            d
        });
        Op::Data(d).col()
    }

    pub fn postorder(cs: impl IntoIterator<Item = Col>) -> Vec<Col> {
        let mut seen = HashSet::new();
        let mut out = vec![];
        let mut stack = vec![];
        for c in cs {
            stack.push((c, false));
            while let Some((c, done)) = stack.pop() {
                if done {
                    out.push(c);
                } else if seen.insert(c) {
                    stack.push((c, true));
                    for a in c.op().args().into_iter().rev() {
                        stack.push((a, false));
                    }
                }
            }
        }
        out
    }
}

impl Op {
    pub fn map(self, mut f: impl FnMut(Col) -> Col) -> Self {
        use Op::*;
        match self {
            Data(_) | Index(..) | Lit(..) => self,
            Drop(s, n, x) => Drop(s, n, f(x)),
            Rank(w, t, x) => Rank(w, f(t), f(x)),
            Extract(s, w, x) => Extract(s, w, f(x)),
            Not(x) => Not(f(x)),
            Mux(x, y, z) => Mux(f(x), f(y), f(z)),
            Cat(x, y) => Cat(f(x), f(y)),
            Lookup(x, y) => Lookup(f(x), f(y)),
            App(x, y) => App(f(x), f(y)),
            And(x, y) => And(f(x), f(y)),
            Or(x, y) => Or(f(x), f(y)),
            Xor(x, y) => Xor(f(x), f(y)),
            Eq(x, y) => Eq(f(x), f(y)),
            Ult(x, y) => Ult(f(x), f(y)),
            Add(x, y) => Add(f(x), f(y)),
            Sub(x, y) => Sub(f(x), f(y)),
            Mul(x, y) => Mul(f(x), f(y)),
            Udiv(x, y) => Udiv(f(x), f(y)),
            Umod(x, y) => Umod(f(x), f(y)),
            Shl(x, y) => Shl(f(x), f(y)),
            Lshr(x, y) => Lshr(f(x), f(y)),
        }
    }

    pub fn args(&self) -> Vec<Col> {
        let mut out = vec![];
        self.clone().map(|x| {
            out.push(x);
            x
        });
        out
    }

    pub fn shape(&self) -> (usize, usize) {
        use Op::*;
        let dims = |x: Col| (x.n(), x.w());
        match *self {
            Data(d) => (d.n(), d.w()),
            Index(n, w) => (n, w),
            Lit(n, ref k) => (n, k.w()),
            Cat(x, y) => {
                assert_eq!(x.w(), y.w());
                (x.n() + y.n(), x.w())
            }
            Drop(s, n, x) => {
                assert!(s + n <= x.n());
                (n, x.w())
            }
            Lookup(t, x) => (x.n(), t.w()),
            Rank(w, t, x) => {
                assert_eq!(t.w(), x.w());
                (x.n(), w)
            }
            App(x, y) => {
                assert_eq!(x.n(), y.n());
                (x.n(), x.w() + y.w())
            }
            Extract(_, w, x) => (x.n(), w),
            Not(x) => dims(x),
            Mux(c, x, y) => {
                assert_eq!(dims(c), (x.n(), 1));
                assert_eq!(dims(x), dims(y));
                dims(x)
            }
            Eq(x, y) | Ult(x, y) => {
                assert_eq!(dims(x), dims(y));
                (x.n(), 1)
            }
            Shl(x, y) | Lshr(x, y) => {
                assert_eq!(x.n(), y.n());
                dims(x)
            }
            And(x, y)
            | Or(x, y)
            | Xor(x, y)
            | Add(x, y)
            | Sub(x, y)
            | Mul(x, y)
            | Udiv(x, y)
            | Umod(x, y) => {
                assert_eq!(dims(x), dims(y));
                dims(x)
            }
        }
    }

    /// Intern exactly.
    pub fn col(self) -> Col {
        let (n, w) = self.shape();
        STORE.with_borrow_mut(|s| {
            if let Some(&c) = s.intern.get(&self) {
                return c;
            }
            let c = Col(s.cols.len().try_into().unwrap());
            s.cols.push((self.clone(), n, w));
            s.intern.insert(self, c);
            c
        })
    }
}

/// Root goals of column IR, `Col.All` and `Col.Sorted`.
#[derive(Clone, Copy, Debug, Hash, Eq, PartialEq, Ord, PartialOrd)]
pub enum Goal {
    All(Col),
    Sorted(Col),
}

impl Goal {
    pub fn col(self) -> Col {
        match self {
            Self::All(c) | Self::Sorted(c) => c,
        }
    }
    pub fn run(self) -> Proof {
        intern(Step::Run(self))
    }
}

/// A proof DAG node (closed term).
#[derive(Clone, Copy, Debug, Hash, Eq, PartialEq, Ord, PartialOrd)]
pub struct Proof(u32);

#[derive(Clone, Debug, Hash, Eq, PartialEq)]
pub enum Arg {
    Nat(usize),
    Large(Box<Bv>), // as Nat
    Col(Col),
    Pr(Proof),
    TrueRefl,
}

#[derive(Clone, Debug, Hash, Eq, PartialEq)]
pub enum Step {
    Run(Goal),
    Call(String, Vec<Arg>),

    AsSame(Col, Col, Proof),
    AsGoal(Goal, Proof),
}

fn intern(step: Step) -> Proof {
    STORE.with_borrow_mut(|s| {
        if let Some(&p) = s.proof_ids.get(&step) {
            return p;
        }
        let p = Proof(s.proofs.len().try_into().unwrap());
        let step = Rc::new(step);
        s.proofs.push(step.clone());
        s.proof_ids.insert(step, p);
        p
    })
}
impl Proof {
    pub fn id(self) -> usize {
        self.0 as usize
    }
    pub fn step(self) -> Step {
        STORE.with_borrow(|s| (*s.proofs[self.id()]).clone())
    }

    /// Apply the named lemma in `OAI.Tactic.RelationalAlgebra.ColumnRewrite`.
    pub fn call(name: impl Into<String>, args: impl Into<Vec<Arg>>) -> Self {
        intern(Step::Call(name.into(), args.into()))
    }

    /// Mark as proving CStep.Same n w k x y.
    pub fn same(self, a: Col, b: Col) -> Self {
        assert_eq!(a.n(), b.n());
        intern(Step::AsSame(a, b, self))
    }
    pub fn all(self, c: Col) -> Self {
        intern(Step::AsGoal(Goal::All(c), self))
    }
    pub fn sorted(self, c: Col) -> Self {
        intern(Step::AsGoal(Goal::Sorted(c), self))
    }
}
