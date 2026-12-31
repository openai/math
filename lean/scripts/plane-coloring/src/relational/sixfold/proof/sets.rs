//! Persistent word sets and proofs of set relations.

use crate::sixfold::*;
use std::{
    array::from_fn,
    collections::{HashMap, HashSet},
};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) enum Node {
    Empty,
    Tip(Raw),
    Fork(S, S),
}

impl Node {
    pub(super) fn row(self) -> (bool, B<38>) {
        match self {
            Node::Tip(w) => (true, B(w.0)),
            Node::Fork(l, r) => (false, B(l.0 as u64 | (r.0 as u64) << 19)),
            Node::Empty => (false, B(0)), // 0 ignored
        }
    }
}

#[derive(Clone, Copy)]
struct Span {
    lo: Raw,
    hi: Raw,
}

fn high(x: u64) -> u64 {
    if x == 0 { 0 } else { 1 << x.ilog2() }
}

impl Span {
    /// Highest differing bit (0 for tip)
    fn bit(self) -> u64 {
        high(self.lo.0 ^ self.hi.0)
    }

    fn both(self, other: Self) -> Self {
        Self { lo: self.lo.min(other.lo), hi: self.hi.max(other.hi) }
    }

    fn separate(self, other: Self) -> bool {
        self.hi < other.lo || other.hi < self.lo
    }

    /// If below/at a prefix of the bit trie: am I in the left or
    /// right half, or do I straddle both?
    fn side(self, bit: u64) -> Option<bool> {
        match self.bit().cmp(&bit) {
            std::cmp::Ordering::Less => Some(self.lo.0 & bit != 0),
            std::cmp::Ordering::Equal => None,
            _ => unreachable!(),
        }
    }
}

struct Entry {
    node: Node,
    span: Span,
    len: u32,
    marks: Mark,
    supply: Supply,
}

impl S {
    pub const EMPTY: S = S(0);
    pub fn empty(self) -> bool {
        self == S::EMPTY
    }
}

#[derive(Default)]
pub(super) struct Caches {
    join: HashMap<(S, S), S>,
    sub: HashSet<(S, S)>,
    apart: HashSet<(S, S)>,
}

pub(super) struct Forest {
    entries: Vec<Entry>,
    interner: HashMap<Node, S>,
    caches: Caches,
}

impl Default for Forest {
    fn default() -> Self {
        let mut f = Forest { entries: vec![], interner: HashMap::new(), caches: Caches::default() };
        f.intern(Node::Empty);
        f
    }
}

impl Forest {
    fn at(&self, s: S) -> &Entry {
        &self.entries[s.0 as usize]
    }

    fn intern(&mut self, node: Node) -> (S, bool) {
        if let Some(&s) = self.interner.get(&node) {
            return (s, false);
        }
        let entry = match node {
            Node::Empty => Entry {
                node,
                span: Span { lo: Raw(u64::MAX), hi: Raw(0) },
                len: 0,
                marks: 0,
                supply: [0; 6],
            },
            Node::Tip(w) => Entry {
                node,
                span: Span { lo: w, hi: w },
                len: 1,
                marks: w.mark(),
                supply: w.supply(),
            },
            Node::Fork(l, r) => {
                let l = self.at(l);
                let r = self.at(r);
                let span = l.span.both(r.span);
                assert!(l.len > 0 && r.len > 0);
                assert_eq!(l.span.side(span.bit()), Some(false));
                assert_eq!(r.span.side(span.bit()), Some(true));
                Entry {
                    node,
                    span,
                    len: l.len + r.len,
                    marks: l.marks | r.marks,
                    supply: from_fn(|i| l.supply[i] | r.supply[i]),
                }
            }
        };

        let s = S(self.entries.len().try_into().unwrap());
        self.entries.push(entry);
        self.interner.insert(node, s);
        (s, true)
    }

    pub(super) fn nodes(&self) -> impl Iterator<Item = Node> {
        self.entries.iter().map(|e| e.node)
    }
}

// Every interned tip comes with its One fact and every fork with its
// Split. Every non-empty set has Bounds at its span endpoints.
impl Proof {
    pub(super) fn node(&self, s: S) -> Node {
        self.forest.borrow().at(s).node
    }
    pub fn len(&self, s: S) -> usize {
        self.forest.borrow().at(s).len as usize
    }
    pub fn marks(&self, s: S) -> Mark {
        self.forest.borrow().at(s).marks
    }
    pub fn supply(&self, s: S) -> Supply {
        self.forest.borrow().at(s).supply
    }

    fn span(&self, s: S) -> Span {
        assert!(!s.empty());
        self.forest.borrow().at(s).span
    }

    pub fn first(&self, s: S) -> Raw {
        self.span(s).lo
    }

    fn children(&self, s: S) -> (S, S) {
        if let Node::Fork(l, r) = self.node(s) { (l, r) } else { panic!("not a fork") }
    }

    fn bisect(&self, s: S, bit: u64) -> (S, S) {
        match self.span(s).side(bit) {
            None => self.children(s),
            Some(false) => (s, S::EMPTY),
            Some(true) => (S::EMPTY, s),
        }
    }

    pub fn one(&self, w: Raw) -> S {
        let (s, new) = self.forest.borrow_mut().intern(Node::Tip(w));
        if new {
            step!(self, oneTip, s, w);
            step!(self, boundTip, s, w);
        }
        s
    }

    fn combine(&self, l: S, r: S) -> S {
        if l.empty() {
            return r;
        }
        if r.empty() {
            return l;
        }
        let (s, new) = self.forest.borrow_mut().intern(Node::Fork(l, r));
        if new {
            self.apart(l, r);
            let (x, y) = (self.span(l), self.span(r));
            step!(self, splitFork, s, l, r);
            step!(self, boundUnion, s, l, r, x.lo, x.hi, y.lo, y.hi);
        }
        s
    }
}

// Convenience functions below do not derive relations.
impl Proof {
    pub fn words(&self, s: S) -> Vec<Raw> {
        fn push(p: &Proof, out: &mut Vec<Raw>, s: S) {
            match p.node(s) {
                Node::Empty => {}
                Node::Tip(w) => out.push(w),
                Node::Fork(a, b) => {
                    push(p, out, a);
                    push(p, out, b);
                }
            }
        }
        let mut out = Vec::with_capacity(self.len(s));
        push(self, &mut out, s);
        out
    }

    pub fn set(&self, words: impl IntoIterator<Item = Raw>) -> S {
        let mut v: Vec<_> = words.into_iter().collect();
        v.sort_unstable();
        v.dedup();
        self.of_sorted(&v)
    }

    pub fn of_sorted(&self, v: &[Raw]) -> S {
        if v.len() == 0 {
            return S::EMPTY;
        }
        if v.len() == 1 {
            return self.one(v[0]);
        }
        assert!(v[0] < v[v.len() - 1]);
        let bit = high(v[0].0 ^ v[v.len() - 1].0);
        let i = v.partition_point(|w| w.0 & bit == 0);
        self.combine(self.of_sorted(&v[..i]), self.of_sorted(&v[i..]))
    }

    pub fn minus(&self, x: S, y: S) -> S {
        self.mask_set(x, y, false)
    }

    pub fn inter(&self, x: S, y: S) -> S {
        self.mask_set(x, y, true)
    }

    fn mask_set(&self, x: S, y: S, keep: bool) -> S {
        if x.empty() || y.empty() || self.span(x).separate(self.span(y)) {
            return if keep { S::EMPTY } else { x };
        }
        if x == y {
            return if keep { x } else { S::EMPTY };
        }
        let bit = self.span(x).both(self.span(y)).bit();
        let (l, r) = self.bisect(x, bit);
        let (a, b) = self.bisect(y, bit);
        self.combine(self.mask_set(l, a, keep), self.mask_set(r, b, keep))
    }
}

impl Proof {
    /// Disjoint union, deriving Split.
    pub fn join(&self, a: S, b: S) -> S {
        if let Some(&s) = self.forest.borrow().caches.join.get(&(a, b)) {
            return s;
        }
        let s = if a.empty() {
            step!(self, splitNilLeft, b);
            b
        } else if b.empty() {
            step!(self, splitNilRight, a);
            a
        } else if self.first(a) > self.first(b) {
            let s = self.join(b, a);
            step!(self, splitSwap, s, b, a);
            s
        } else {
            assert_ne!(self.first(a), self.first(b));
            let bit = self.span(a).both(self.span(b)).bit();
            let (ax, ay) = self.bisect(a, bit);
            let (bx, by) = self.bisect(b, bit);
            if ay.empty() && bx.empty() {
                self.combine(a, b)
            } else {
                // If both pieces of a (respectively b) are nonempty,
                // its split fact is automatic.

                if ay.empty() {
                    self.join(ax, ay);
                }
                if bx.empty() || by.empty() {
                    self.join(bx, by);
                }
                let x = self.join(ax, bx);
                let y = self.join(ay, by);
                let s = self.combine(x, y);
                step!(self, splitGrid, s, x, y, a, b, ax, bx, ay, by);
                s
            }
        };
        self.forest.borrow_mut().caches.join.insert((a, b), s);
        s
    }

    /// Derive Split(s,a,b).
    pub fn split(&self, s: S, a: S, b: S) {
        assert_eq!(s, self.join(a, b));
    }

    pub fn apart(&self, x: S, y: S) {
        if !self.forest.borrow_mut().caches.apart.insert((x, y)) {
            return;
        }
        if x.empty() {
            step!(self, apartEmpty, y);
            return;
        }
        if !y.empty() {
            let (p, q) = (self.span(x), self.span(y));
            if p.hi < q.lo {
                step!(self, apartBounds, x, y, p.lo, p.hi, q.lo, q.hi);
                return;
            }
            if !p.separate(q) && p.bit() >= q.bit() {
                let (l, r) = self.children(x);
                self.apart(l, y);
                self.apart(r, y);
                step!(self, apartSplit, x, l, r, y);
                return;
            }
        }
        self.apart(y, x);
        step!(self, apartSwap, y, x);
    }

    /// Derive Included(x,y).
    pub fn sub(&self, x: S, y: S) {
        if self.forest.borrow().caches.sub.contains(&(x, y)) {
            return;
        }
        if x.empty() {
            step!(self, subEmpty, y);
        } else {
            // Descend y until aligned with x. Share paths when proving
            // inclusion of many subtrees into a common y.
            let z = self.descend(y, self.span(x));
            if x == z {
                return;
            }

            if z != y {
                self.sub(x, z);
                step!(self, subTrans, x, z, y);
            } else {
                let (xl, xr) = self.children(x);
                let (yl, yr) = self.children(y);
                self.sub(xl, yl);
                self.sub(xr, yr);
                step!(self, subGrid, x, xl, xr, y, yl, yr);
            }
        }
        self.forest.borrow_mut().caches.sub.insert((x, y));
    }

    fn descend(&self, y: S, p: Span) -> S {
        let mut x = y;
        if self.forest.borrow_mut().caches.sub.insert((x, y)) {
            step!(self, subRefl, y);
        }
        loop {
            let q = self.span(x);
            assert!(q.lo <= p.lo && p.hi <= q.hi);
            let Some(side) = p.side(q.bit()) else {
                return x;
            };
            let (l, r) = self.children(x);
            let child = if side { r } else { l };
            if self.forest.borrow_mut().caches.sub.insert((child, y)) {
                if side {
                    step!(self, subDownR, x, l, r, y);
                } else {
                    step!(self, subDownL, x, l, r, y);
                }
            }
            x = child;
        }
    }

    /// Intersection with Meet fact.
    pub fn meet(&self, x: S, y: S) -> S {
        if self.len(y) < self.len(x) {
            let i = self.meet(y, x);
            step!(self, meetSwap, y, x, i);
            return i;
        }
        let i = self.inter(x, y);
        let j = self.minus(x, y);
        self.split(x, i, j);
        self.sub(i, y);
        self.apart(j, y);
        step!(self, meetIntro, x, y, i, j);
        i
    }
}
