//! Reader and evaluator for the word/logic IR exported from Lean.

use crate::finite_model::num::Num;
use std::{fs, str::SplitAsciiWhitespace};

#[derive(Clone, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub struct App {
    pub id: u32,
    pub arg: Num,
}

impl App {
    pub fn new(id: usize, arg: Num) -> Self {
        App { id: id.try_into().unwrap(), arg }
    }
}

/// Inclusive interval of stage indices (or later, of SAT keys).
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub struct Interval {
    pub lo: u32,
    pub hi: u32,
}

pub const ALL: Interval = Interval { lo: 0, hi: 0xffffff };

impl Interval {
    pub fn contains(self, x: u32) -> bool {
        self.lo <= x && x <= self.hi
    }
    pub fn empty(self) -> bool {
        self.hi < self.lo
    }
    pub fn cap(self, r: Self) -> Self {
        Self { lo: self.lo.max(r.lo), hi: self.hi.min(r.hi) }
    }
}

pub struct Layout {
    pub widths: Vec<usize>,
}

type Id = usize;

pub struct Sym {
    pub params: Layout,
    pub rigid: Id,
    pub def: Option<usize>,
}

pub struct Lit {
    pub id: usize,
    pub neg: bool,
    pub arg: Id,
}

pub type Bounds = Option<(Id, Id)>;

pub enum D {
    Lit(Lit),
    Or(Box<D>, Box<D>),
    Guard(Id, Box<D>),
    Loop(usize, Bounds, Box<D>),
}

pub struct Rule {
    pub params: Layout,
    /// Guard split as conjunction for pruning.
    pub guard: Vec<Id>,
    pub want: bool,
    pub range: Bounds,
    pub head: Option<Lit>,
    pub body: D,
}

pub struct Query {
    pub n: u32,
    lot: Id,
    ix: Id,
    keep: Id,
    pub body: D,
}

#[derive(Default)]
pub struct Schema {
    nodes: Vec<Node>,
    tables: Vec<Vec<Num>>,
    pub syms: Vec<Sym>,
    pub rules: Vec<Rule>,
    pub query: Option<Query>,
}

struct Node {
    width: usize,
    op: Op,
    need: usize, // depends only on this many low arg bits
    inner: bool, // may depend on loop idx
}

enum Op {
    Lot,
    Arg(usize),
    Idx,
    Lit(Num),
    Lookup(usize, Id),
    Extract(usize, Id),
    Mux(Id, Id, Id),
    Not(Id),
    Bin(Bin, Id, Id),
}

enum Bin {
    App,
    And,
    Or,
    Xor,
    Eq,
    Ult,
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    Shl,
    Shr,
}

impl Schema {
    pub fn read(path: &str) -> Self {
        let file = fs::read_to_string(path).expect("read schema");
        let mut lines = file.lines();
        lines.find(|s| *s == "finite-model-schema 1").expect("schema header");

        let mut s = Schema::default();
        for line in lines {
            let mut p = Parser(line.split_ascii_whitespace());
            match p.take() {
                "table" => {
                    assert_eq!(p.us(), s.tables.len());
                    let (w, n) = (p.us(), p.us());
                    let x = Num::hex(p.take());
                    let table = (0..n)
                        .map(|i| {
                            Num::build(
                                |j| {
                                    let mut z = 0;
                                    for k in j * 64..((j + 1) * 64).min(w) {
                                        z |= x.bit(k * n + i) << (k % 64);
                                    }
                                    z
                                },
                                w,
                            )
                        })
                        .collect();
                    s.tables.push(table);
                }
                "node" => {
                    assert_eq!(p.us(), s.nodes.len());
                    let w = p.us();
                    s.add_node(w, p.op(w));
                }
                "sym" => {
                    assert_eq!(p.us(), s.syms.len());
                    let params = p.layout();
                    let rigid = p.us();
                    let def = match p.take() {
                        "-" => None,
                        i => Some(i.parse().unwrap()),
                    };
                    s.syms.push(Sym { params, rigid, def });
                }
                "rule" => {
                    assert_eq!(p.us(), s.rules.len());
                    let params = p.layout();
                    let want = p.bool();
                    let guard = s.split(p.us());
                    let range = p.bounds();
                    let head = match p.take() {
                        "-" => None,
                        "lit" => Some(p.lit()),
                        _ => panic!("bad head"),
                    };
                    let body = p.body();
                    s.rules.push(Rule { params, want, guard, range, head, body });
                }
                "query" => {
                    s.query = Some(Query {
                        n: p.take().parse().unwrap(),
                        lot: p.us(),
                        ix: p.us(),
                        keep: p.us(),
                        body: p.body(),
                    });
                }
                "end-schema" => return s,
                tag => panic!("bad tag: {tag}"),
            }
            assert!(p.0.next().is_none());
        }
        panic!("missing end-schema");
    }

    fn add_node(&mut self, width: usize, op: Op) {
        let mut need = 0;
        let mut inner = false;
        let mut child = |i: Id| {
            let n = &self.nodes[i];
            need = need.max(n.need);
            inner |= n.inner;
        };
        match op {
            Op::Lot | Op::Lit(_) => {}
            Op::Arg(k) => need = k + width,
            Op::Idx => inner = true,
            Op::Lookup(_, x) | Op::Extract(_, x) | Op::Not(x) => child(x),
            Op::Mux(c, x, y) => {
                child(c);
                child(x);
                child(y);
            }
            Op::Bin(_, x, y) => {
                child(x);
                child(y);
            }
        }
        self.nodes.push(Node { width, op, need, inner });
    }

    pub fn need(&self, id: Id) -> usize {
        self.nodes[id].need
    }

    fn split(&self, id: Id) -> Vec<Id> {
        let mut seen = std::collections::HashSet::new();
        let mut todo = vec![id];
        let mut out = Vec::new();
        while let Some(i) = todo.pop() {
            if seen.insert(i) {
                if let Op::Bin(Bin::And, x, y) = self.nodes[i].op {
                    todo.push(y);
                    todo.push(x);
                } else {
                    out.push(i);
                }
            }
        }
        out.sort_by_key(|i| self.need(*i));
        out
    }

    pub fn eval(&self) -> Eval {
        let max = self.nodes.iter().map(|n| n.need).max().unwrap_or(0);
        Eval {
            lot: 0,
            arg: Num::ZERO,
            idx: Num::ZERO,
            time: 1,
            since: vec![1; max + 1],
            cache: vec![(0, Num::ZERO); self.nodes.len()],
        }
    }
}

struct Parser<'a>(SplitAsciiWhitespace<'a>);

impl<'a> Parser<'a> {
    fn take(&mut self) -> &'a str {
        self.0.next().unwrap()
    }
    fn us(&mut self) -> usize {
        self.take().parse().unwrap()
    }
    fn bool(&mut self) -> bool {
        match self.take() {
            "0" => false,
            "1" => true,
            _ => panic!("bad boolean"),
        }
    }
    fn layout(&mut self) -> Layout {
        self.take();
        let widths = (0..self.us())
            .map(|_| {
                self.take();
                self.us()
            })
            .collect();
        Layout { widths }
    }
    fn bounds(&mut self) -> Bounds {
        match self.take() {
            "-" => None,
            "range" => Some((self.us(), self.us())),
            _ => panic!("bad bounds"),
        }
    }
    fn lit(&mut self) -> Lit {
        Lit { id: self.us(), neg: self.bool(), arg: self.us() }
    }
    fn body(&mut self) -> D {
        match self.take() {
            "lit" => D::Lit(self.lit()),
            "or" => D::Or(Box::new(self.body()), Box::new(self.body())),
            "guard" => D::Guard(self.us(), Box::new(self.body())),
            "loop" => D::Loop(self.us(), self.bounds(), Box::new(self.body())),
            _ => panic!("bad body"),
        }
    }
    fn op(&mut self, w: usize) -> Op {
        match self.take() {
            "lot" => Op::Lot,
            "arg" => Op::Arg(self.us()),
            "idx" => Op::Idx,
            "lit" => Op::Lit(Num::hex(self.take()).extract(0, w)),
            "lookup" => Op::Lookup(self.us(), self.us()),
            "extract" => Op::Extract(self.us(), self.us()),
            "mux" => Op::Mux(self.us(), self.us(), self.us()),
            "not" => Op::Not(self.us()),
            tag => Op::Bin(
                match tag {
                    "app" => Bin::App,
                    "and" => Bin::And,
                    "or" => Bin::Or,
                    "xor" => Bin::Xor,
                    "eq" => Bin::Eq,
                    "ult" => Bin::Ult,
                    "add" => Bin::Add,
                    "sub" => Bin::Sub,
                    "mul" => Bin::Mul,
                    "udiv" => Bin::Div,
                    "umod" => Bin::Mod,
                    "shl" => Bin::Shl,
                    "lshr" => Bin::Shr,
                    _ => panic!("bad op"),
                },
                self.us(),
                self.us(),
            ),
        }
    }
}

/// Scratch space for word evaluation; caches results up to a change
/// in the relevant part of the environment. Paired with its schema.
pub struct Eval {
    lot: u32,
    arg: Num,
    idx: Num,
    time: u64,
    since: Vec<u64>, // latest change of (lot, low i bits of arg)
    cache: Vec<(u64, Num)>,
}

impl Eval {
    #[inline]
    pub fn set(&mut self, lot: u32, arg: &Num) {
        self.time += 1;
        if self.lot != lot {
            self.since.fill(self.time);
        } else if &self.arg != arg {
            let mut i = 0;
            let k = loop {
                let xor = self.arg.word(i) ^ arg.word(i);
                if xor != 0 {
                    break 64 * i + xor.trailing_zeros() as usize;
                }
                i += 1;
            };
            if k < self.since.len() {
                self.since[k + 1..].fill(self.time);
            }
        }
        self.lot = lot;
        self.arg = arg.clone();
        self.idx = Num::ZERO;
    }

    pub fn set_idx(&mut self, x: Num) {
        self.time += 1;
        self.idx = x;
    }

    pub fn get(&mut self, s: &Schema, id: Id) -> Num {
        let n = &s.nodes[id];
        let t = if n.inner { self.time } else { self.since[n.need] };
        if self.cache[id].0 == t {
            return self.cache[id].1.clone();
        }
        let w = n.width;
        let x = match n.op {
            Op::Lot => self.lot.into(),
            Op::Arg(k) => self.arg.extract(k, w),
            Op::Idx => self.idx.extract(0, w),
            Op::Lit(ref k) => return k.clone(),
            Op::Lookup(tab, i) => {
                s.tables[tab].get(self.get(s, i).saturate()).cloned().unwrap_or_default()
            }
            Op::Extract(k, i) => self.get(s, i).extract(k, w),
            Op::Mux(c, i, j) => {
                let cond = self.get(s, c).bool();
                self.get(s, if cond { i } else { j })
            }
            Op::Not(i) => self.get(s, i).bitwise(&Num::ZERO, |x, _| !x, w),
            Op::Bin(ref op, i, j) => {
                let x = self.get(s, i);
                let y = self.get(s, j);
                match op {
                    Bin::App => x.append(&y, s.nodes[j].width, w),
                    Bin::And => x.bitwise(&y, |a, b| a & b, w),
                    Bin::Or => x.bitwise(&y, |a, b| a | b, w),
                    Bin::Xor => x.bitwise(&y, |a, b| a ^ b, w),
                    Bin::Eq => (x == y).into(),
                    Bin::Ult => (x < y).into(),
                    Bin::Add => x.add(&y, false, w),
                    Bin::Sub => x.add(&y, true, w),
                    Bin::Mul => x.mul(&y, w),
                    Bin::Div => x.divmod(&y).0,
                    Bin::Mod => x.divmod(&y).1,
                    Bin::Shl => x.append(&Num::ZERO, y.saturate(), w),
                    Bin::Shr => x.extract(y.saturate(), w),
                }
            }
        };
        self.cache[id] = (t, x.clone());
        x
    }

    pub fn range(&mut self, s: &Schema, rule: &Rule) -> Interval {
        if let Some((l, h)) = rule.range {
            Interval { lo: self.get(s, l).as_u32(), hi: self.get(s, h).as_u32() }
        } else {
            ALL
        }
    }

    pub fn rigid(&mut self, s: &Schema, lot: u32, a: &App) -> bool {
        if lot < 0x80000000 {
            return true;
        }
        self.set(lot, &a.arg);
        self.get(s, s.syms[a.id as usize].rigid).bool()
    }

    pub fn lit(&mut self, s: &Schema, l: &Lit) -> (App, bool) {
        (App::new(l.id, self.get(s, l.arg)), l.neg)
    }

    pub fn body(&mut self, s: &Schema, d: &D, out: &mut Vec<(App, bool)>) {
        match d {
            D::Lit(l) => out.push(self.lit(s, l)),
            D::Or(a, b) => {
                self.body(s, a, out);
                self.body(s, b, out);
            }
            D::Guard(g, a) => {
                if self.get(s, *g).bool() {
                    self.body(s, a, out);
                }
            }
            D::Loop(w, b, a) => self.unroll(s, *w, *b, |ev, _| ev.body(s, a, out)),
        }
    }

    pub fn unroll(&mut self, s: &Schema, w: usize, b: Bounds, mut f: impl FnMut(&mut Self, &Num)) {
        let (mut i, hi) = match b {
            None => (Num::ZERO, Num::pow2(w)),
            Some((l, h)) => (self.get(s, l), self.get(s, h)),
        };
        let old = self.idx.clone();
        while i < hi {
            self.set_idx(i.clone());
            f(self, &i);
            i = i.succ();
        }
        self.set_idx(old);
    }

    pub fn query_key(&mut self, s: &Schema, row: u32) -> Option<(u32, u32)> {
        let q = s.query.as_ref().unwrap();
        assert!(row < q.n);
        self.set(0, &row.into());
        if !self.get(s, q.keep).bool() {
            return None;
        }
        Some((self.get(s, q.lot).as_u32(), self.get(s, q.ix).as_u32()))
    }
}

impl Layout {
    pub fn width(&self) -> usize {
        self.widths.iter().sum()
    }
}

/// SAT key: lot index ++ ix.
pub fn key(lot: u32, ix: u32) -> u32 {
    assert!(lot < 256 && ALL.contains(ix));
    (lot << 24) | ix
}

pub fn keyed(lot: u32, r: Interval) -> Interval {
    Interval { lo: key(lot, r.lo), hi: key(lot, r.hi) }
}
