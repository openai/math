//! Column slice wiring and horizontal recovery.
//!
//! Invariant through this pass: every Extract in the mapped columns is
//! positive length, in bounds, narrower than the source, not nested.
//! Holds on input thanks to simplification, with or without aggressive
//! slicing.

use super::*;

/// Ordered low to high (reverse base, then start ascending). A canonical
/// order helps reuse columns. Sometimes reverse base order also helps
/// reassembling results (high pieces may have been constructed first).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct Span {
    base: Reverse<Col>,
    lo: usize,
    // For tied starts, longer first.
    len: Reverse<usize>,
}

pub(super) fn view(c: Col) -> Span {
    let (lo, base) = if let Op::Extract(lo, _, t) = c.op() { (lo, t) } else { (0, c) };
    Span { base: Reverse(base), lo, len: Reverse(c.w()) }
}

impl Span {
    pub(super) fn base(self) -> Col {
        self.base.0
    }
    pub(super) fn w(self) -> usize {
        self.len.0
    }
    fn hi(self) -> usize {
        self.lo + self.w()
    }

    /// Union in order, if overlapping or touching.
    pub(super) fn merge(self, other: Span) -> Option<Span> {
        if self.base != other.base || self.hi() < other.lo {
            return None;
        }
        assert!(self.lo <= other.lo);
        Some(Self { len: Reverse(self.hi().max(other.hi()) - self.lo), ..self })
    }

    /// Offset for subspan.
    fn offset(self, s: Span) -> Option<usize> {
        (self.base == s.base && self.lo <= s.lo && s.hi() <= self.hi()).then(|| s.lo - self.lo)
    }

    fn col(self) -> Col {
        let c = self.base();
        if self.w() == c.w() { c } else { c.slice(self.lo, self.w()) }
    }
}

/// Local coalescing after mapping arguments.
pub(super) fn coalesce(eq: &mut Equalities, mut x: Col) -> Col {
    while let Some(y) = simplify::wire_step(eq, x, false) {
        x = y;
    }
    x
}

pub(super) struct Pack {
    pub table: Col,
    parts: Vec<(Span, usize)>,
}

/// App tree for merged spans.
pub(super) fn pack(spans: &[Span]) -> Pack {
    fn join(spans: &[Span], w: usize) -> Col {
        if spans.len() == 1 {
            return spans[0].col();
        }
        let (i, k) = halve(spans, w, |s| s.w());
        join(&spans[i..], w - k).app(join(&spans[..i], k))
    }
    let mut parts = Vec::with_capacity(spans.len());
    let mut w = 0;
    for &s in spans {
        parts.push((s, w));
        w += s.w();
    }
    Pack { parts, table: join(spans, w) }
}

impl Pack {
    fn offset(&self, s: Span) -> usize {
        let i = self.parts.partition_point(|&(p, _)| p <= s);
        let (p, k) = self.parts[i - 1];
        k + p.offset(s).unwrap()
    }

    /// Given out equivalent to lookup(table,q) and a demand s
    /// covered by some payload part, return its slice out of the batch.
    /// Establish equivalence with lookup(s,q).
    pub(super) fn recover(&self, eq: &mut Equalities, s: Span, q: Col, out: Col) -> Col {
        let t = self.table;
        let payload = s.col();
        if t == payload {
            return out;
        }
        let k = self.offset(s);
        let w = s.w();
        assert!(w < t.w());
        let slice = t.slice(k, w);

        // Reduce extraction from table *exactly* to payload:
        // through the App tree, then extract-extract within a leaf
        // (or identity).
        let mut x = slice;
        while x != payload {
            x = simplify::wire_step(eq, x, true).expect("extract from pack");
        }

        let a = eq.congr(payload.lookup(q), slice.lookup(q));
        let b = eq.rule(
            a,
            t.lookup(q).slice(k, w),
            "lookupExtract",
            args![q.n(), t.w(), q.w(), t.n(), k, w, t, q],
        );
        eq.congr(b, out.slice(k, w))
    }
}
