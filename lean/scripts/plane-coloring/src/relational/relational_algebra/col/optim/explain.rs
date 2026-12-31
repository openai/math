//! Collecting equality justifications.
//!
//! During optimization we equate columns by rewrites or by congruence. The
//! optimizer can do many passes without explicitly referencing proofs. At the
//! end we extract a proof of each needed equality using a stored spanning
//! forest. Adjacent congruences (e.g. across multiple passes) fused.
//!
//! `explain(x,y)` looks at the path in this forest. Split into rewrite
//! edges and runs of congruence edges. Each run is treated as a single
//! congruence; recursively explain equality between corresponding children of
//! the run's endpoints. Terminates since each child pair is connected by
//! edges strictly earlier than the run's newest edge: each congruence is
//! recorded after the child equalities are established.
//!
//! We memoize on pairs. Intended for fairly short paths; not optimized for
//! long chains.

use super::*;

#[derive(Default)]
pub(super) struct Equalities {
    links: HashMap<Col, Link>,
}

// Oriented spanning tree. Keep exact edges, but also a union-find link for
// quick connectivity.
struct Link {
    edge: Option<Edge>,
    rep: Col,  // union-find
    size: u32, // roots
}

struct Edge {
    to: Col,
    // None for congruence; else lemma proving Same a b (where b=to
    // unless reoriented).
    reason: Option<Box<Rewrite>>,
}
struct Rewrite {
    a: Col,
    name: &'static str,
    args: Vec<Arg>,
}

impl Equalities {
    fn root(&self, x: Col) -> Col {
        match self.links.get(&x) {
            Some(link) if link.rep != x => self.root(link.rep),
            _ => x,
        }
    }

    fn size(&mut self, x: Col) -> u32 {
        self.links.entry(x).or_insert(Link { edge: None, rep: x, size: 1 }).size
    }

    fn union(&mut self, a: Col, b: Col, why: Option<Rewrite>) {
        if a == b {
            return;
        }
        assert_eq!((a.n(), a.w()), (b.n(), b.w()));
        let ra = self.root(a);
        let rb = self.root(b);
        if ra == rb {
            return;
        }
        let (here, small, there, big) =
            if self.size(ra) <= self.size(rb) { (a, ra, b, rb) } else { (b, rb, a, ra) };
        let count = self.size(small);
        self.links.get_mut(&small).unwrap().rep = big;
        self.links.get_mut(&big).unwrap().size += count;

        // Attach here → there, flipping path from here to old root.
        let mut x = here;
        let mut arrow = Edge { to: there, reason: why.map(Box::new) };
        while let Some(old) = self.links.get_mut(&x).unwrap().edge.replace(arrow) {
            arrow = Edge { to: x, reason: old.reason };
            x = old.to;
        }
    }

    /// Record a lemma instance proving `Same a.n a b`. Returns b.
    pub(super) fn rule(&mut self, a: Col, b: Col, name: &'static str, args: Vec<Arg>) -> Col {
        self.union(a, b, Some(Rewrite { a, name, args }));
        b
    }

    /// Record a congruence given the corresponding arguments are
    /// already equivalent. Returns b.
    pub(super) fn congr(&mut self, a: Col, b: Col) -> Col {
        if a != b {
            assert_eq!(a.op().map(|x| self.root(x)), b.op().map(|x| self.root(x)));
            self.union(a, b, None);
        }
        b
    }

    fn extractor(mut self) -> Extractor {
        for l in self.links.values_mut() {
            l.size = u32::MAX;
        }
        Extractor { forest: self, cache: HashMap::new() }
    }

    /// Transfer proofs back from the optimized roots.
    pub(super) fn finish(self, goals: &[Goal], roots: &[Col]) -> Vec<Proof> {
        assert_eq!(goals.len(), roots.len());
        let mut e = self.extractor();
        goals.iter().zip(roots).map(|(&g, &r)| e.transfer(g, r)).collect()
    }
}

struct Extractor {
    forest: Equalities,
    cache: HashMap<(Col, Col), Proof>,
}

enum Split {
    Congruence,
    Edge { from: Col },
    Via(Col),
}

impl Extractor {
    fn depth(&mut self, x: Col) -> u32 {
        let mut path = vec![];
        let mut i = x;
        let mut d = loop {
            let l = &self.forest.links[&i];
            if l.size != u32::MAX {
                break l.size;
            }
            if let Some(e) = &l.edge {
                path.push(i);
                i = e.to;
            } else {
                break 0;
            }
        };
        for i in path.into_iter().rev() {
            d += 1;
            self.forest.links.get_mut(&i).unwrap().size = d;
        }
        d
    }
    fn edge(&self, x: Col) -> &Edge {
        self.forest.links[&x].edge.as_ref().unwrap()
    }

    /// Path nonempty. If nontrivial, split near middle (in number of
    /// rewrites) without cutting runs of congruences.
    fn split(&mut self, x: Col, y: Col) -> Split {
        let (mut l, mut r) = (x, y);
        let (mut i, mut j) = (self.depth(l), self.depth(r));
        let mut left = vec![];
        let mut right = vec![];
        while l != r {
            let (v, d, list) =
                if i >= j { (&mut l, &mut i, &mut left) } else { (&mut r, &mut j, &mut right) };
            let edge = self.edge(*v);
            if edge.reason.is_some() {
                list.push(*v);
            }
            *v = edge.to;
            *d -= 1;
        }
        left.extend(right.into_iter().rev());
        if left.is_empty() {
            return Split::Congruence;
        }
        let from = left[left.len() / 2];
        let to = self.edge(from).to;
        if from != x && from != y {
            Split::Via(from)
        } else if to != x && to != y {
            Split::Via(to)
        } else {
            Split::Edge { from }
        }
    }

    /// Proof of Same x y.
    fn explain(&mut self, x: Col, y: Col) -> Proof {
        if let Some(&p) = self.cache.get(&(x, y)) {
            return p;
        }
        let n = x.n();
        let w = x.w();
        let rev = |p: Proof| Proof::call("symm", args![n, w, y, x, p]);
        let proof = if let Some(&p) = self.cache.get(&(y, x)) {
            rev(p)
        } else if x == y {
            Proof::call("refl", args![n, w, x])
        } else {
            match self.split(x, y) {
                Split::Congruence => self.congr(x, y),
                Split::Edge { from } => {
                    let reason = self.edge(from).reason.as_ref().unwrap();
                    let p = Proof::call(reason.name, reason.args.clone());
                    if reason.a == x { p } else { rev(p) }
                }
                Split::Via(z) => Proof::call(
                    "trans",
                    args![n, w, x, z, y, self.explain(x, z), self.explain(z, y)],
                ),
            }
        };
        let proof = proof.same(x, y); // type hint for proof splitting
        self.cache.insert((x, y), proof);
        proof
    }

    fn congr(&mut self, x: Col, y: Col) -> Proof {
        use Op::*;
        let op = x.op();
        let a = op.args();
        let b = y.op().args();
        let n = x.n();
        let w = a[0].w();
        let mut drop_ok = false;
        let (name, mut args) = match op {
            Extract(s, k, _) => ("congExtract", args![n, w, s, k]),
            Cat(l, _) => ("congCat", args![n, w, l.n()]),
            Drop(s, _, t) => {
                drop_ok = true;
                ("congDrop", args![n, w, s, t.n()])
            }
            Lookup(t, i) => ("congLookup", args![n, w, i.w(), t.n()]),
            Rank(k, t, _) => ("congRank", args![n, w, k, t.n()]),
            Mux(..) => ("congMux", args![n, x.w()]),
            App(_, l) => ("congApp", args![n, w, l.w()]),
            Shl(_, l) => ("congShl", args![n, w, l.w()]),
            Lshr(_, l) => ("congLshr", args![n, w, l.w()]),
            Not(..) => ("congNot", args![n, w]),
            And(..) => ("congAnd", args![n, w]),
            Or(..) => ("congOr", args![n, w]),
            Xor(..) => ("congXor", args![n, w]),
            Eq(..) => ("congEq", args![n, w]),
            Ult(..) => ("congUlt", args![n, w]),
            Add(..) => ("congAdd", args![n, w]),
            Sub(..) => ("congSub", args![n, w]),
            Mul(..) => ("congMul", args![n, w]),
            Udiv(..) => ("congUdiv", args![n, w]),
            Umod(..) => ("congUmod", args![n, w]),
            Data(_) | Index(..) | Lit(..) => unreachable!(),
        };
        args.extend(a.iter().chain(&b).map(|&v| v.arg()));
        for (v, w) in a.into_iter().zip(b) {
            args.push(self.explain(v, w).arg());
        }
        if drop_ok {
            args.push(OK);
        }
        Proof::call(name, args)
    }

    fn transfer(&mut self, goal: Goal, y: Col) -> Proof {
        use Goal::*;
        let x = goal.col();
        let n = y.n();
        assert_eq!(self.forest.root(x), self.forest.root(y));
        match goal {
            All(_) => {
                if n == 0 {
                    return Proof::call("allEmpty", args![x]);
                }
                let p = if matches!(y.op(),Op::Lit(_,c) if c.to_bool()) {
                    Proof::call("allOne", args![n])
                } else {
                    All(y).run()
                };
                if y == x {
                    p
                } else {
                    Proof::call("transferAll", args![n, x, y, self.explain(x, y), p]).all(x)
                }
            }
            Sorted(_) => {
                let w = y.w();
                let p = if let Op::Lit(_, c) = y.op() {
                    Proof::call("sortedLit", args![n, w, c])
                } else {
                    Sorted(y).run()
                };
                if y == x {
                    p
                } else {
                    Proof::call("transferSorted", args![n, w, x, y, self.explain(x, y), p])
                        .sorted(x)
                }
            }
        }
    }
}
