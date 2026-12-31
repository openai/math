//! Batch lookups: group query columns (amortize processing the source)
//! and pack payloads (amortize query routing/keys; fuse field slices).
//! Also group queries for ranks, preserving fusable lookup-at-rank pairs.
//! Intended in particular to exploit cross-query sharing and support
//! placement and sparse filtering optimizations in the planner.
//!
//! Heuristics for these certificates. Very approximate, shape-based:
//! e.g. joining queries can sometimes *increase* cost, especially with
//! local queries, or the cost of splitting the result. Use with backend-sized
//! shapes; as elsewhere, assume 64-bit.
//!
//! * schedule: dependency-respecting opportunities
//! * rectangle: grouping within an antichain
//! * pack: payload slices
//! * rows: query concatenation

use super::*;
use crate::relational_algebra::bits;
use std::cmp::Reverse;
use std::collections::BTreeMap;

/// Gather batching parameters.
#[derive(Clone, Debug)]
pub struct Batch {
    /// Permit concatenating queries whose length is ≤ max(4096, source length / this).
    /// 0 to skip this (still pack payloads).
    pub divisor: usize,
    /// Target packet width limit for payload packing, for tall tables.
    /// Single lookups may still use wider payloads. For smaller jobs may pack
    /// wider (~same chunk bit size).
    pub packet: usize,
}

impl Default for Batch {
    fn default() -> Self {
        Self { divisor: 8, packet: 96 }
    }
}

mod pack;
mod rectangle;
mod rows;
mod schedule;

impl Batch {
    /// Queries longer than this are not combined with other queries.
    /// Soft batch row limit twice this, hard four times this.
    fn short(&self, m: usize) -> usize {
        m.checked_div(self.divisor).map_or(0, |x| x.clamp(4096, 1 << 37))
    }

    /// Nominal width limit on the new packed payload (excluding tags),
    /// for batches up to n rows.
    fn width(&self, m: usize, n: usize) -> usize {
        let scale = 1 << 17;
        let len = m.max(n).clamp(1, scale);
        let limit = self.packet.min(1 << 19);
        (limit * scale / len).min(limit * 3).min(1 << 20).saturating_sub(bits(m))
    }
}

/// Rewrite state. map holds new columns (equivalences registered).
/// Besides rewriting gathers we coalesce Extract slices — so e.g.
/// overlapping demand for payloads produced by an earlier batch can
/// collapse.
struct Pass<'a> {
    cfg: &'a Batch,
    eq: &'a mut Equalities,
    map: HashMap<Col, Col>,
    reads: HashMap<Col, Col>, // rank → lookup of same table at that rank
}

pub(super) fn run(eq: &mut Equalities, roots: &mut [Col], cfg: &Batch) {
    let nodes = Col::postorder(roots.iter().copied());
    let mut reads = HashMap::new();
    for &c in &nodes {
        if let Op::Lookup(t, q) = c.op()
            && rank_lookup(t, q)
        {
            reads.insert(q, c);
        }
    }
    let mut pass = Pass { cfg, eq, reads, map: HashMap::with_capacity(nodes.len()) };
    let schedule = schedule::make(cfg, nodes);
    for batch in schedule.groups() {
        pass.advance(batch);
    }
    for c in roots {
        *c = pass.map[c];
    }
}

/// When concatenating queries of different widths we zero extend; avoid
/// mixing in very wide keys.
fn class(q: Col) -> usize {
    q.w().max(80)
}

impl Pass<'_> {
    fn advance(&mut self, jobs: &[Col]) {
        if jobs.len() == 1 {
            // No batching. A rank read node may have already been mapped.
            let c = jobs[0];
            if self.map.contains_key(&c) {
                return;
            }
            let x = self.copy(c);
            self.map.insert(c, pack::coalesce(self.eq, x));
            return;
        }
        // Non-singleton opportunities from the scheduler:
        //   ranks (same t,k; short queries), or
        //   lookups (same source length; all queries short and
        //            same class, or all queries identical).
        match jobs[0].op() {
            Op::Rank(k, t, _) => self.ranks(jobs, self.map[&t], k),
            Op::Lookup(t, q) => self.lookups(jobs, t.n(), q.n()),
            _ => unreachable!(),
        }
    }

    /// Congruence to copy with already mapped children.
    fn copy(&mut self, c: Col) -> Col {
        let y = c.op().map(|x| self.map[&x]).col();
        self.eq.congr(c, y)
    }
}

// Split a sequence in two close to weight balance.
fn halve<T>(xs: &[T], total: usize, weight: impl Fn(&T) -> usize) -> (usize, usize) {
    let mut w = weight(&xs[0]);
    for i in 1..xs.len() - 1 {
        let next = w + weight(&xs[i]);
        if next + w >= total {
            return (i, w);
        }
        w = next;
    }
    (xs.len() - 1, w)
}

/// Split a sorted query list at the soft limit.
fn chunks(mut q: &[Col], soft: usize) -> impl Iterator<Item = &[Col]> {
    std::iter::from_fn(move || {
        let mut n = q.first()?.n();
        let mut i = 1;
        while i < q.len() && n + q[i].n() <= soft {
            n += q[i].n();
            i += 1;
        }
        let (a, b) = q.split_at(i);
        q = b;
        Some(a)
    })
}

impl Pass<'_> {
    fn ranks(&mut self, jobs: &[Col], t: Col, k: usize) {
        let mut queries = BTreeMap::<Col, Vec<Col>>::new();
        for &job in jobs {
            let new = self.copy(job);
            if let Some(&c) = self.reads.get(&job) {
                // Both rank and read will be batched.
                self.eq.congr(c, t.lookup(new));
            }
            let Op::Rank(_, _, q) = new.op() else { unreachable!() };
            queries.entry(q).or_default().push(job);
        }
        let list: Vec<_> = queries.keys().copied().collect();
        for qs in chunks(&list, 2 * self.cfg.short(t.n())) {
            let read = qs.iter().any(|q| queries[q].iter().any(|j| self.reads.contains_key(j)));
            let out = rows::gather(self.eq, t, qs, Some(k), read);
            for q in qs {
                for &job in &queries[q] {
                    self.map.insert(job, out.values[q]);
                    if let Some(&c) = self.reads.get(&job) {
                        self.map.insert(c, out.reads[q]);
                    }
                }
            }
        }
    }

    fn lookups(&mut self, jobs: &[Col], m: usize, first_n: usize) {
        // Demands (table,query): the edges of a sparse bipartite graph.
        let mut pairs = BTreeMap::new();
        for &job in jobs {
            let Op::Lookup(t, q) = self.copy(job).op() else { unreachable!() };
            pairs.entry((pack::view(t), q)).or_insert_with(Vec::new).push(job);
        }

        let short = self.cfg.short(m);
        let width = self.cfg.width(m, first_n.max(4 * short));
        for rect in rectangle::plan(m, short, width, pairs.keys().copied()) {
            // One lookup of packed payloads on concatenated queries;
            // recover results for the actual demands.
            let pack = pack::pack(&rect.spans);
            let out = rows::gather(self.eq, pack.table, &rect.queries, None, false);
            for (s, q) in rect.demands {
                let result = pack.recover(self.eq, s, q, out.values[&q]);
                for &job in &pairs[&(s, q)] {
                    self.map.insert(job, result);
                }
            }
        }
    }
}
