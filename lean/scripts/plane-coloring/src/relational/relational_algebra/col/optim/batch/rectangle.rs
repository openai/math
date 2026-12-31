//! Form batches from independent lookup demands with a common source
//! length. These are edges between payload columns (viewed as slices)
//! and query columns. Batch = rectangle of edges served by one lookup.
//! May overfetch; payload width based on coalescing slices.
//!
//! Prefer to batch vertically first (combining *different* queries for
//! one payload). This is particularly important when queries are short
//! but the source is long. After that, pack horizontally across payloads
//! wanted by exactly the same queries. Finally some opportunistic merges.

use super::*;
use pack::Span;

type Demand = (Span, Col);

#[derive(Default)]
pub(super) struct Rectangle {
    pub spans: Vec<Span>,     // union of payloads
    pub queries: Vec<Col>,    // distinct
    pub demands: Vec<Demand>, // covered edges
}

struct Limits {
    m: usize,
    rows: usize,
    width: usize,
}

/// Input demands sorted; queries all short (and compatible widths)
/// or all equal.
pub(super) fn plan(
    m: usize,
    short: usize,
    width: usize,
    demands: impl Iterator<Item = Demand>,
) -> Vec<Rectangle> {
    let mut by_payload = BTreeMap::new();
    for (s, q) in demands {
        by_payload.entry(s).or_insert_with(Vec::new).push(q);
    }

    // Vertical grouping; collect payloads with identical batches of queries.
    let mut groups = BTreeMap::new();
    for (s, list) in by_payload {
        for queries in chunks(&list, 2 * short) {
            groups.entry(queries.to_vec()).or_insert_with(Vec::new).push(s);
        }
    }

    let limits = Limits { m, rows: 4 * short, width };
    let mut rectangles = vec![];
    for (qs, payloads) in groups {
        horizontal(width, &qs, payloads, &mut rectangles);
    }
    agglomerate(&limits, rectangles)
}

/// In-order next-fit; contained slices don't increase width.
/// Can still have substantial redundancy if many payloads are long
/// overlapping (not contained) slices.
fn horizontal(width: usize, qs: &[Col], spans: Vec<Span>, out: &mut Vec<Rectangle>) {
    let mut left = &spans[..];
    while !left.is_empty() {
        let mut rect = Rectangle { queries: qs.to_vec(), ..Rectangle::default() };
        let mut w = 0;
        while let Some((&s, rest)) = left.split_first() {
            // Always allow one (possibly oversized); also subsumed slices.
            let extra = growth(&rect.spans, s);
            if w > 0 && extra > 0 && w + extra > width {
                break;
            }
            push(&mut rect.spans, s);
            rect.demands.extend(qs.iter().map(|&q| (s, q)));
            w += extra;
            left = rest;
        }
        out.push(rect);
    }
}

fn growth(acc: &[Span], s: Span) -> usize {
    if let Some(&p) = acc.last()
        && let Some(t) = p.merge(s)
    {
        t.w() - p.w()
    } else {
        s.w()
    }
}

fn push(acc: &mut Vec<Span>, s: Span) {
    if let Some(p) = acc.last_mut()
        && let Some(t) = p.merge(s)
    {
        *p = t;
    } else {
        acc.push(s);
    }
}

#[derive(Clone, Copy)]
struct Shape {
    w: usize,
    n: usize,
    d: usize, // n plus a per-query overhead
}

impl Rectangle {
    fn shape(&self) -> Shape {
        let n = self.queries.iter().map(|q| q.n()).sum();
        Shape { w: self.spans.iter().map(|s| s.w()).sum(), n, d: n + 128 * self.queries.len() }
    }
}

impl Limits {
    fn want(&self, a: Shape, b: Shape, union: Shape) -> bool {
        if union.n > self.rows.max(a.n.max(b.n)) || union.w > self.width.max(a.w.max(b.w)) {
            return false;
        }

        let common = a.d + b.d - union.d;
        if common == union.d {
            return true;
        }
        // Require some overlap of payloads or substantial query overlap.
        // Cautious about overfetch (can also reduce block-level pruning).
        if union.w == a.w + b.w && 2 * common < a.d.min(b.d) {
            return false;
        }
        // Vertical only, same payload: stick to the original splitting
        // into batches of the soft limit.
        if common == 0 && union.w == a.w && union.w == b.w && union.n > self.rows / 2 {
            return false;
        }

        let cost = |s: Shape| {
            // Rough charge proportional to packet width and source + a
            // multiple of destination rows. High destination weight also
            // penalizes overfetch.
            (s.w + bits(self.m) + 2) as u128 * (self.m + 1024 + 8 * s.d) as u128
        };
        cost(union) * 10 <= (cost(a) + cost(b)) * 9
    }
}

/// Merge nearby pairs for a few rounds, in orders that help match
/// approximately shared queries or payloads.
fn agglomerate(limits: &Limits, mut rs: Vec<Rectangle>) -> Vec<Rectangle> {
    let mut stagnation = 0;
    for round in 0..18 {
        if rs.len() < 2 || stagnation >= 3 {
            break;
        }
        rs.sort_by(|a, b| {
            let fields = || a.spans.cmp(&b.spans);
            let qs = || a.queries.cmp(&b.queries);
            match round % 3 {
                0 => qs().then_with(fields),
                1 => fields().then_with(qs),
                _ => a.queries.iter().rev().cmp(b.queries.iter().rev()).then_with(fields),
            }
        });

        stagnation += 1;
        let mut it = rs.into_iter().peekable();
        rs = vec![];
        while let Some(a) = it.next() {
            if let Some(b) = it.peek() {
                let mut r = Rectangle::default();
                union(&a.spans, &b.spans, |s| push(&mut r.spans, s));
                union(&a.queries, &b.queries, |q| r.queries.push(q));
                if limits.want(a.shape(), b.shape(), r.shape()) {
                    r.demands = a.demands;
                    r.demands.extend(it.next().unwrap().demands);
                    rs.push(r);
                    stagnation = 0;
                    continue;
                }
            }
            rs.push(a);
        }
    }
    rs
}

fn union<T: Copy + Ord>(mut a: &[T], mut b: &[T], mut take: impl FnMut(T)) {
    while let (Some(&x), Some(&y)) = (a.first(), b.first()) {
        take(x.min(y));
        if x <= y {
            a = &a[1..];
        }
        if y <= x {
            b = &b[1..];
        }
    }
    for &x in a {
        take(x);
    }
    for &y in b {
        take(y);
    }
}
