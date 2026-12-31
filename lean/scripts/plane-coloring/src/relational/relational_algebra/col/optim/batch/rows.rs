//! Vertical batching: cat tree on queries (possibly zero extended),
//! mirrored by drop tree on results. At rank jobs we can do the same
//! for reading the table at that rank; keeps that fusable lookup-at-rank
//! shape.

use super::*;

pub(super) struct Output {
    /// Batched result for each (unextended) query
    pub values: HashMap<Col, Col>,
    pub reads: HashMap<Col, Col>,
}

/// Gather across the concatenation of qs. If rank output width given,
/// it's a rank; then can optionally also read the table at that rank.
/// Each returned result is registered as equivalent to an individual
/// unbatched gather of t on that query.
pub(super) fn gather(
    eq: &mut Equalities,
    t: Col,
    qs: &[Col],
    rank: Option<usize>,
    read: bool,
) -> Output {
    let w = qs.iter().map(|q| q.w()).max().unwrap();
    let tree = join(qs, w, qs.iter().map(|q| q.n()).sum());
    let values = rank.map_or(Mode::Lookup, Mode::Rank).run(eq, t, &tree);
    let reads = if read { Mode::Read(rank.unwrap()).run(eq, t, &tree) } else { HashMap::new() };
    Output { values, reads }
}

struct Tree {
    column: Col,
    kind: Kind,
}
enum Kind {
    Leaf(Col),
    Branch(Box<(Tree, Tree)>),
}

fn join(qs: &[Col], w: usize, n: usize) -> Tree {
    if qs.len() == 1 {
        let q = qs[0];
        let column = if q.w() == w { q } else { zero(n, w - q.w()).app(q) };
        return Tree { column, kind: Kind::Leaf(q) };
    }
    let (i, k) = halve(qs, n, |q| q.n());
    let l = join(&qs[..i], w, k);
    let r = join(&qs[i..], w, n - k);
    Tree { column: Op::Cat(l.column, r.column).col(), kind: Kind::Branch(Box::new((l, r))) }
}

#[derive(Clone, Copy)]
enum Mode {
    Lookup,
    Rank(usize),
    Read(usize),
}

impl Mode {
    fn at(self, t: Col, q: Col) -> Col {
        match self {
            Self::Lookup => t.lookup(q),
            Self::Rank(k) => Op::Rank(k, t, q).col(),
            Self::Read(k) => t.lookup(Op::Rank(k, t, q).col()),
        }
    }

    fn run(self, eq: &mut Equalities, t: Col, tree: &Tree) -> HashMap<Col, Col> {
        let mut out = HashMap::new();
        self.descend(eq, &mut out, t, tree, self.at(t, tree.column));
        out
    }

    /// actual is equivalent to virtual gather on the current tree.
    fn descend(
        self,
        eq: &mut Equalities,
        out: &mut HashMap<Col, Col>,
        t: Col,
        tree: &Tree,
        actual: Col,
    ) {
        let m = t.n();
        let w = t.w();
        let c = tree.column;
        let v = self.at(t, c);

        match &tree.kind {
            Kind::Leaf(q) => {
                let q = *q;
                if q != c {
                    assert!(matches!(self, Self::Lookup));
                    eq.rule(
                        v,
                        self.at(t, q),
                        "lookupShorter",
                        args![q.n(), w, c.w() - q.w(), q.w(), m, t, q],
                    );
                }
                out.insert(q, actual);
            }
            Kind::Branch(children) => {
                let (left, right) = children.as_ref();
                let (x, y) = (left.column, right.column);
                let a = x.n();
                let (k, l, r) = match self {
                    Self::Lookup => (c.w(), "batchLookupL", "batchLookupR"),
                    Self::Rank(k) => (k, "batchRankL", "batchRankR"),
                    Self::Read(k) => (k, "batchReadL", "batchReadR"),
                };
                for (child, start, name) in [(left, 0, l), (right, a, r)] {
                    let sub = child.column;
                    let slice = |z| Op::Drop(start, sub.n(), z).col();
                    let mut args = args![w, k, m, a, t, x, y];
                    // right (all these lengths positive)
                    if start != 0 {
                        args.push(sub.n().arg());
                    }
                    let old = eq.rule(self.at(t, sub), slice(v), name, args);
                    let piece = eq.congr(old, slice(actual));
                    self.descend(eq, out, t, child, piece);
                }
            }
        }
    }
}
