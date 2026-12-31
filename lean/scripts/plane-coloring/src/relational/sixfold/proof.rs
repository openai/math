//! Core of the generator: interned dictionaries and basic deductions.

use std::{
    cell::RefCell,
    collections::{HashMap, HashSet},
    hash::Hash,
};

use crate::sixfold::*;

mod sets;
use sets::Node;

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Guide {
    pub k: K,
    pub ord: bool,
    pub reg: bool,
    pub prev: Vec<Tie>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Frame {
    pub g: G,
    pub left: S,
    pub right: S,
    pub target: S,
}

struct Intern<T> {
    data: Vec<T>,
    id: HashMap<T, u32>,
}

impl<T> Default for Intern<T> {
    fn default() -> Self {
        Intern { data: vec![], id: HashMap::new() }
    }
}

impl<T: Clone + Hash + Eq> Intern<T> {
    fn add(&mut self, x: T) -> (u32, bool) {
        if let Some(&i) = self.id.get(&x) {
            return (i, false);
        }
        let i = self.data.len().try_into().unwrap();
        self.id.insert(x.clone(), i);
        self.data.push(x);
        (i, true)
    }
}

/// Datalog derivation under construction.
/// Methods may append steps and intern values. The intended invariants
/// guide construction; actual deductions needed for the result are checked
/// by the Lean proof. Interning follows insertion order; we never depend on
/// hash-table iteration order.
///
/// Automatic facts:
/// - Context for any K
/// - Single, Double or Triple as appropriate for any G
/// - tree structure facts (see sets.rs)
#[derive(Default)]
pub struct Proof {
    tape: RefCell<Tape>,

    forest: RefCell<sets::Forest>,
    contexts: RefCell<Intern<(Mark, Mark)>>,
    supplies: RefCell<Intern<Supply>>,
    guides: RefCell<Intern<Guide>>,
    frames: RefCell<Intern<Frame>>,

    most: RefCell<HashSet<S>>,
    upper: RefCell<HashMap<S, U>>,
    moves: RefCell<HashMap<(Sy, S), S>>,
}

impl Proof {
    pub fn step(&self, rule: &'static str, args: &[crate::relational_algebra::Bv]) {
        self.tape.borrow_mut().push(rule, args);
    }

    pub fn ctx(&self, pos: Mark, neg: Mark) -> K {
        let (i, new) = self.contexts.borrow_mut().add((pos, neg));
        let k = K(i);
        if new {
            step!(self, contextGet, k);
        }
        k
    }

    pub fn context(&self, k: K) -> (Mark, Mark) {
        self.contexts.borrow().data[k.0 as usize]
    }

    pub fn intern_supply(&self, m: Supply) -> U {
        U(self.supplies.borrow_mut().add(m).0)
    }

    pub fn guide(&self, g: G) -> Guide {
        self.guides.borrow().data[g.0 as usize].clone()
    }

    pub fn export(self, args: &mut crate::relational_rules::Args) -> Tape {
        let mut table = |name: &str, col| {
            assert!(
                args.tables
                    .insert(name.to_string(), crate::relational_algebra::Table::lit(col))
                    .is_none()
            );
        };

        table("tree", column(self.forest.into_inner().nodes().map(Node::row)));
        table("ctxts", column(self.contexts.into_inner().data));
        table("supplies", column(self.supplies.into_inner().data));
        table(
            "guides",
            column(self.guides.into_inner().data.into_iter().map(|d| {
                assert!(d.prev.len() <= 2);
                let n = B::<2>(d.prev.len() as u64);
                let a = d.prev.first().copied().unwrap_or_default();
                let b = d.prev.get(1).copied().unwrap_or_default();
                (d.k, ((d.ord, d.reg), (n, (a, b))))
            })),
        );

        let frames = self.frames.into_inner().data;
        table("frameGuide", column(frames.iter().map(|f| f.g)));
        table("frameSets", column(frames.iter().map(|f| (f.left, (f.right, f.target)))));

        self.tape.into_inner()
    }
}

// In this file names in capitals such as Upper, Top refer to
// predicates and results in Registry.lean.

impl Proof {
    /// Return marks(s), deriving Most.
    fn most(&self, s: S) -> Mark {
        if self.most.borrow_mut().insert(s) {
            match self.node(s) {
                Node::Empty => step!(self, mostEmpty),
                Node::Tip(w) => step!(self, mostOne, s, w),
                Node::Fork(l, r) => step!(self, mostSplit, s, l, r, self.most(l), self.most(r)),
            }
        }
        self.marks(s)
    }

    /// Return supply ID, deriving Upper.
    pub fn upper(&self, s: S) -> U {
        if let Some(&u) = self.upper.borrow().get(&s) {
            return u;
        }
        let u = self.intern_supply(self.supply(s));
        match self.node(s) {
            Node::Empty => step!(self, upperEmpty, u),
            Node::Tip(w) => step!(self, upperOne, s, w, u),
            Node::Fork(l, r) => {
                let i = self.upper(l);
                let j = self.upper(r);
                step!(self, plusIntro, i, j, u);
                step!(self, upperSplit, s, l, r, i, j, u);
            }
        }
        self.upper.borrow_mut().insert(s, u);
        u
    }

    /// Image of set; Moves.
    pub fn image(&self, z: Sy, s: S) -> S {
        if let Some(&t) = self.moves.borrow().get(&(z, s)) {
            return t;
        }
        let t = match self.node(s) {
            Node::Empty => {
                step!(self, movesEmpty, z);
                S::EMPTY
            }
            Node::Tip(w) => {
                let t = self.one(z.word(w));
                step!(self, movesOne, z, s, t, w);
                t
            }
            Node::Fork(l, r) => {
                let (a, b) = (self.image(z, l), self.image(z, r));
                let t = self.join(a, b);
                step!(self, movesSplit, z, s, l, r, t, a, b);
                t
            }
        };
        self.moves.borrow_mut().insert((z, s), t);
        t
    }

    /// Preimage of set; Moves.
    pub fn back(&self, z: Sy, t: S) -> S {
        let inv = z.inv();
        let s = self.set(self.words(t).into_iter().map(|w| inv.word(w)));
        assert_eq!(self.image(z, s), t);
        s
    }

    /// Marker constraints of q must be included in
    /// those of k after applying z.
    pub fn maps(&self, z: Sy, k: K, q: K) {
        let (p, n) = self.context(k);
        let (a, b) = self.context(q);
        assert!(a & !z.mark(p) == 0 && b & !z.mark(n) == 0);
        step!(self, mapsIntro, z, k, q);
    }

    /// Given Lost(q) and marker inclusion as in maps, derive Lost(k).
    pub fn lost_transport(&self, k: K, q: K, z: Sy) {
        self.maps(z, k, q);
        step!(self, lostMove, z, k, q);
    }

    /// Binary split on singleton mask m. Both branches must be Lost.
    pub fn lost_cases(&self, k: K, m: Mark) {
        let (p, n) = self.context(k);
        let (a, b) = (self.ctx(p | m, n), self.ctx(p, n | m));
        assert_eq!(m.count_ones(), 1);
        step!(self, lostSplit, k, B::<6>(m.trailing_zeros() as u64), a, b);
    }

    /// Marker test. s is empty or missing a positive.
    pub fn fails(&self, k: K, s: S) -> bool {
        s.empty() || self.context(k).0 & !self.marks(s) != 0
    }

    pub fn missing(&self, k: K, s: S) {
        assert!(self.fails(k, s));
        if s.empty() {
            step!(self, missingEmpty, k);
        } else {
            step!(self, missingMost, k, s, self.most(s));
        }
    }

    /// Derive Lost(k) assuming Top(k,s) and s fails marker test.
    pub fn dead(&self, k: K, s: S) {
        self.missing(k, s);
        step!(self, lostMissing, k, s);
    }

    /// Given Top(k,x), tighten k: fill negative marker information
    /// from x. Requires x displays no negative markers. Derives
    /// Implies(k,q) (also when equal).
    pub fn tight(&self, k: K, x: S) -> K {
        let (p, n) = self.context(k);
        let m = self.marks(x);
        assert_eq!(n & m, 0);
        let q = self.ctx(p, !m);
        if k == q {
            step!(self, impliesRaw, k, q);
        } else {
            self.most(x);
            step!(self, impliesMost, k, x, m, q);
        }
        q
    }

    /// Given Top(q,x) and a strengthening k of q (syntactic), derive Top(k,x).
    pub fn restrict(&self, q: K, k: K, x: S) {
        if k != q {
            step!(self, impliesRaw, k, q);
            step!(self, topWeaken, k, q, x);
        }
    }

    /// Given Top(k,x) and Ban(k,b), derive Top for x \ b. b subset of x,
    /// if empty the Ban fact not required.
    pub fn trim(&self, k: K, x: S, b: S) -> S {
        if b.empty() {
            return x;
        }
        let y = self.minus(x, b);
        self.split(x, y, b);
        step!(self, topTrim, k, x, y, b);
        y
    }
}

impl Proof {
    /// As trim, removing a set given Ban on its singletons.
    pub fn trim_words(&self, k: K, x: S, words: Vec<Raw>) -> S {
        fn collect(p: &Proof, k: K, b: S) {
            if let Node::Fork(l, r) = p.node(b) {
                collect(p, k, l);
                collect(p, k, r);
                step!(p, banSplit, k, b, l, r);
            }
        }
        let b = self.set(words);
        collect(self, k, b);
        self.trim(k, x, b)
    }
}
mod grid;
