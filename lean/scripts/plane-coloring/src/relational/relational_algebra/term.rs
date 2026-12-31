use super::*;

/// Bit width representing n (including n).
pub fn bits(n: usize) -> usize {
    (usize::BITS - n.leading_zeros()) as usize
}

/// Typed expression DAG identifier in a thread-local arena.
/// Identity is syntactic equality. Order is topological.
#[derive(Clone, Copy, Hash, Eq, PartialEq, Ord, PartialOrd, Debug)]
pub struct Tm(u32);

/// Table identifier. Total lookup, zero out of bounds.
#[derive(Clone, Copy, Hash, Eq, PartialEq, Ord, PartialOrd, Debug)]
pub struct Table(u32);

macro_rules! nodes {
    ($(
        $(#[$meta:meta])*
        $ctor:ident($($par:ident : $ty:ty),*; $($x:ident),*)
    )*) => {
        /// A single operation of a bit-vector term.
        #[derive(Clone, Hash, Eq, PartialEq, Ord, PartialOrd, Debug)]
        pub enum Node<X=Tm> { $(
            $(#[$meta])*
            $ctor($($ty,)* $(#[doc=stringify!($x)] X),*)
        ),* }

        impl<X> Node<X> {
            pub fn map<Y>(self, mut f: impl FnMut(X)->Y) -> Node<Y> {
                match self { $(
                    Self::$ctor($($par,)* $($x),*) => Node::$ctor($($par,)* $(f($x)),*)
                ),* }
            }
            pub fn try_map<Y,E>(self, mut f: impl FnMut(X)->Result<Y,E>) -> Result<Node<Y>,E> {
                Ok(match self { $(
                    Self::$ctor($($par,)* $($x),*) => Node::$ctor($($par,)* $(f($x)?),*)
                ),* })
            }
        }
    };
    (@arg $x:ident $ty:ident) => {$ty};
}

nodes! {
    /// Width and variable index (same width/index means same variable).
    Var(w:usize, idx:usize;)
    Lit(v:Bv;)
    /// Only for evaluation during planning; not supported in proofs.
    Call(op:External; x)
    /// Total lookup. Index width arbitrary.
    Row(t:Table; idx)
    /// Number of table rows strictly less than k; output width bits(t.n()).
    /// For certification required that t nondecreasing (duplicates allowed).
    Rank(t:Table; k)
    App(;hi,lo)
    Extract(start:usize, len:usize; x)
    Mux(;c,x,y)
    Not(;x)
    And(;x,y)
    Or(;x,y)
    Xor(;x,y)
    Eq(;x,y)
    Ult(;x,y)
    Add(;x,y)
    Sub(;x,y)
    Mul(;x,y)
    Udiv(;x,y)
    Umod(;x,y)
    Shl(;x,y)
    Lshr(;x,y)
}

#[derive(Clone, Debug)]
pub enum Source {
    Lit(Rc<Column>),
    /// Literal requiring one-chunk packed representation.
    Input(Rc<Column>),
    /// Expression in variable (bits(n),0), evaluated in-bounds.
    Map(Tm),
}

#[derive(Default)]
struct Arena {
    terms: Vec<(Node, usize)>,
    intern: HashMap<Node, Tm>,
    tables: Vec<(usize, usize, Source)>,
    maps: HashMap<(usize, Tm), Table>,
}

thread_local! { static ARENA: RefCell<Arena> = RefCell::default(); }

impl Node {
    pub fn w(&self) -> usize {
        use Node::*;
        match self {
            Var(w, _) => *w,
            Lit(v) => v.w(),
            Call(op, x) => {
                assert_eq!(x.w(), op.input_w());
                op.output_w()
            }
            Row(t, _) => t.w(),
            Rank(t, k) => {
                assert_eq!(t.w(), k.w());
                t.bits()
            }
            App(x, y) => x.w() + y.w(),
            Extract(_, w, _) => *w,
            Mux(c, x, y) => {
                assert_eq!(c.w(), 1);
                assert_eq!(x.w(), y.w());
                x.w()
            }
            Not(x) | Shl(x, _) | Lshr(x, _) => x.w(),
            Eq(x, y) | Ult(x, y) => {
                assert_eq!(x.w(), y.w());
                1
            }
            And(x, y)
            | Or(x, y)
            | Xor(x, y)
            | Add(x, y)
            | Sub(x, y)
            | Mul(x, y)
            | Udiv(x, y)
            | Umod(x, y) => {
                assert_eq!(x.w(), y.w());
                x.w()
            }
        }
    }
    /// Intern verbatim; no simplification.
    pub fn tm(self) -> Tm {
        let w = self.w();
        ARENA.with_borrow_mut(|a| {
            if let Some(&t) = a.intern.get(&self) {
                return t;
            }
            let t = Tm(a.terms.len().try_into().unwrap());
            a.terms.push((self.clone(), w));
            a.intern.insert(self, t);
            t
        })
    }
}

macro_rules! binops {
    ($($name:ident $ctor:ident)*) => { $(
        pub fn $name(self,y:Self)->Self { Node::$ctor(self,y).tm() }
    )* }
}

impl Tm {
    pub fn id(self) -> usize {
        self.0 as usize
    }
    pub fn node(self) -> Node {
        ARENA.with_borrow(|a| a.terms[self.id()].0.clone())
    }
    pub fn w(self) -> usize {
        ARENA.with_borrow(|a| a.terms[self.id()].1)
    }

    pub fn var(w: usize, idx: usize) -> Self {
        Node::Var(w, idx).tm()
    }
    pub fn index(n: usize) -> Self {
        Self::var(bits(n), 0)
    }

    pub fn lit(v: Bv) -> Self {
        Node::Lit(v).tm()
    }
    pub fn nat(w: usize, k: usize) -> Self {
        Self::lit(Bv::new(w, k))
    }
    pub fn zero(w: usize) -> Self {
        Self::nat(w, 0)
    }
    pub fn ones(w: usize) -> Self {
        Self::lit(Bv::ones(w))
    }
    pub fn bool(b: bool) -> Self {
        Self::lit(Bv::bool(b))
    }

    pub fn extract(self, start: usize, len: usize) -> Self {
        Node::Extract(start, len, self).tm()
    }
    pub fn resize(self, w: usize) -> Self {
        self.extract(0, w)
    }
    pub fn mux(self, x: Self, y: Self) -> Self {
        Node::Mux(self, x, y).tm()
    }
    pub fn not(self) -> Self {
        Node::Not(self).tm()
    }
    binops! {
        app App   and And   or Or   xor Xor   eqb Eq   ult Ult
        add Add   sub Sub   mul Mul   udiv Udiv   umod Umod   shl Shl   lshr Lshr
    }
    /// Width must be bits(n).
    pub fn below(self, n: usize) -> Self {
        self.ult(Self::nat(bits(n), n))
    }

    /// First component low; balanced tree.
    pub fn pack(xs: &[Self]) -> Self {
        Self::fold(xs, || Self::zero(0), |l, h| h.app(l))
    }
    pub fn all(xs: &[Self]) -> Self {
        Self::fold(xs, || Self::bool(true), Self::and)
    }
    pub fn any(xs: &[Self]) -> Self {
        Self::fold(xs, || Self::bool(false), Self::or)
    }
    fn fold(
        xs: &[Self],
        empty: impl Fn() -> Self + Copy,
        op: impl Fn(Self, Self) -> Self + Copy,
    ) -> Self {
        match xs {
            [] => empty(),
            [x] => *x,
            _ => {
                let (l, h) = xs.split_at(xs.len() / 2);
                op(Self::fold(l, empty, op), Self::fold(h, empty, op))
            }
        }
    }

    pub fn postorder(roots: impl IntoIterator<Item = Tm>) -> Vec<Tm> {
        fn go(t: Tm, seen: &mut HashSet<Tm>, out: &mut Vec<Tm>) {
            if seen.insert(t) {
                t.node().map(|x| go(x, seen, out));
                out.push(t);
            }
        }
        let (mut seen, mut out) = (HashSet::new(), Vec::new());
        for t in roots {
            go(t, &mut seen, &mut out);
        }
        out
    }
    pub fn vars(self) -> Vec<Tm> {
        Self::postorder([self]).into_iter().filter(|t| matches!(t.node(), Node::Var(..))).collect()
    }

    /// Bottom-up replacement with memoization. Returned closure retains cache.
    pub fn transform(mut f: impl FnMut(Tm, Node) -> Tm) -> impl FnMut(Tm) -> Tm {
        fn go(t: Tm, m: &mut HashMap<Tm, Tm>, f: &mut impl FnMut(Tm, Node) -> Tm) -> Tm {
            if let Some(&r) = m.get(&t) {
                return r;
            }
            let node = t.node().map(|x| go(x, m, f));
            let r = f(t, node);
            m.insert(t, r);
            r
        }
        let mut m = HashMap::new();
        move |t| go(t, &mut m, &mut f)
    }

    pub fn subst_fn(mut var: impl FnMut(Tm) -> Tm) -> impl FnMut(Tm) -> Tm {
        Self::transform(move |t, n| match n {
            Node::Var(..) => {
                let y = var(t);
                assert_eq!(y.w(), t.w());
                y
            }
            _ => n.tm(),
        })
    }
    pub fn subst(self, var: impl FnMut(Tm) -> Tm) -> Tm {
        Self::subst_fn(var)(self)
    }
    pub fn at(self, idx: Tm) -> Tm {
        self.subst(|v| {
            assert_eq!(v, Tm::var(idx.w(), 0));
            idx
        })
    }
}

impl Table {
    fn new(n: usize, w: usize, src: Source) -> Self {
        ARENA.with_borrow_mut(|a| {
            let t = Table(a.tables.len().try_into().unwrap());
            a.tables.push((n, w, src));
            t
        })
    }
    /// Creates fresh table. Reuse IDs where desired.
    pub fn lit(data: impl Into<Rc<Column>>) -> Self {
        let d = data.into();
        Self::new(d.len(), d.w(), Source::Lit(d))
    }
    /// Like lit, but force one-chunk packed representation. For small LUTs.
    pub fn input(data: impl Into<Rc<Column>>) -> Self {
        let d = data.into();
        Self::new(d.len(), d.w(), Source::Input(d))
    }
    pub fn map(n: usize, body: Tm) -> Self {
        let key = (n, body);
        if let Some(t) = ARENA.with_borrow(|a| a.maps.get(&key).copied()) {
            return t;
        }
        for v in body.vars() {
            assert_eq!(v, Tm::index(n));
        }
        let t = Self::new(n, body.w(), Source::Map(body));
        ARENA.with_borrow_mut(|a| a.maps.insert(key, t));
        t
    }

    pub fn id(self) -> usize {
        self.0 as usize
    }
    pub fn n(self) -> usize {
        ARENA.with_borrow(|a| a.tables[self.id()].0)
    }
    pub fn w(self) -> usize {
        ARENA.with_borrow(|a| a.tables[self.id()].1)
    }
    pub fn source(self) -> Source {
        ARENA.with_borrow(|a| a.tables[self.id()].2.clone())
    }
    pub fn bits(self) -> usize {
        bits(self.n())
    }

    pub fn row(self, idx: Tm) -> Tm {
        Node::Row(self, idx).tm()
    }
    pub fn rank(self, k: Tm) -> Tm {
        Node::Rank(self, k).tm()
    }
    /// Membership test for sorted table.
    pub fn has(self, k: Tm) -> Tm {
        let i = self.rank(k);
        i.below(self.n()).and(self.row(i).eqb(k))
    }
}

impl Table {
    /// Like lit, but deduplicate by contents across calls to intern.
    pub fn intern(data: impl Into<Rc<Column>>) -> Self {
        use std::hash::{BuildHasher, RandomState};
        #[derive(Default)]
        struct Cache {
            hash: RandomState,
            map: HashMap<u64, Vec<Table>>,
        }
        thread_local! { static CACHE: RefCell<Cache> = RefCell::default(); }
        let data = data.into();
        CACHE.with_borrow_mut(|cache| {
            let h = cache.hash.hash_one(&data);
            let ids = cache.map.entry(h).or_default();
            for &id in ids.iter() {
                let Source::Lit(other) = id.source() else { unreachable!() };
                if data == other {
                    return id;
                }
            }
            let id = Table::lit(data);
            ids.push(id);
            id
        })
    }
}
