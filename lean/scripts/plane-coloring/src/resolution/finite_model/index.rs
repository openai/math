//! Subsumption index for matching the family of query rows against solver
//! result clauses (cores), accounting for lot + stage interval.
//!
//! Partition intervals by smallest dyadic block containing them. In each
//! bucket use a compressed set trie (literal order by increasing frequency).
//! Heuristic for the batches here; no asymptotic speed guarantees.

use crate::finite_model::schema::Interval;
use std::collections::HashMap;

pub type Id = (u32, u32);

pub struct Entry {
    pub lits: Vec<u32>,
    pub range: Interval,
    pub id: Id,
}

impl Entry {
    fn block(&self) -> (u32, u32) {
        let d = 32 - (self.range.lo ^ self.range.hi).leading_zeros();
        // Blocks don't cross lot boundaries; d <= 24.
        (d, self.range.lo >> d)
    }
}

fn hull(a: Interval, b: Interval) -> Interval {
    Interval { lo: a.lo.min(b.lo), hi: a.hi.max(b.hi) }
}

const NONE: u32 = u32::MAX;

/// Entries in the subtree share prefix of length depth. Duplicate sets in a
/// block need at most two representatives: all intervals contain midpoint.
struct Node {
    first: u32,
    depth: u32,
    range: Interval,
    min_len: u32,
    terminal: [u32; 2], // or NONE
    start: u32,
    end: u32,
}

pub struct Index {
    entries: Vec<Entry>,
    rank: Vec<u32>, // NONE if not occurring
    nodes: Vec<Node>,
    edges: Vec<(u32, u32)>, // literal, node
    roots: HashMap<(u32, u32), u32>,
    levels: Vec<u32>,
}

fn code(i: usize) -> u32 {
    let i = u32::try_from(i).unwrap();
    assert!(i != NONE);
    i
}

impl Index {
    pub fn new(mut entries: Vec<Entry>, num_literals: usize) -> Self {
        let mut rank = vec![0u32; num_literals];
        for e in &mut entries {
            e.lits.sort_unstable();
            e.lits.dedup();
            for &l in &e.lits {
                rank[l as usize] += 1;
            }
        }
        let mut freq: Vec<_> = rank
            .iter()
            .enumerate()
            .filter_map(|(i, &n)| (n != 0).then_some((n, i as u32)))
            .collect();
        freq.sort_unstable();
        rank.fill(NONE);
        for (r, (_, i)) in freq.into_iter().enumerate() {
            rank[i as usize] = code(r);
        }
        for e in &mut entries {
            for l in &mut e.lits {
                *l = rank[*l as usize];
            }
            e.lits.sort_unstable();
        }
        entries
            .sort_unstable_by(|a, b| (a.block(), &a.lits, a.id).cmp(&(b.block(), &b.lits, b.id)));

        let mut t = Index {
            entries,
            rank,
            nodes: vec![],
            edges: vec![],
            roots: HashMap::new(),
            levels: vec![],
        };
        let mut i = 0;
        while i < t.entries.len() {
            let key = t.entries[i].block();
            let j = i + t.entries[i..].partition_point(|e| e.block() == key);
            let root = t.build(i, j, 0);
            t.roots.insert(key, root);
            t.levels.push(key.0);
            i = j;
        }
        // Wider intervals first, for more reuse.
        t.levels.dedup();
        t.levels.reverse();
        t
    }

    fn build(&mut self, first: usize, stop: usize, shared: usize) -> u32 {
        let mut d = shared;
        let e = &self.entries[first];
        let last = &self.entries[stop - 1].lits;
        while d < e.lits.len() && d < last.len() && e.lits[d] == last[d] {
            d += 1;
        }

        let mut range = e.range;
        let mut min_len = code(e.lits.len());
        let mut i = first;
        let terminal = if d == e.lits.len() {
            let mut ends = [code(first); 2];
            while i < stop && self.entries[i].lits.len() == d {
                let r = self.entries[i].range;
                if r.lo < range.lo {
                    ends[0] = code(i);
                }
                if r.hi > range.hi {
                    ends[1] = code(i);
                }
                range = hull(range, r);
                i += 1;
            }
            ends
        } else {
            [NONE; 2]
        };

        let mut edges = vec![];
        while i < stop {
            let l = self.entries[i].lits[d];
            let j = i + self.entries[i..stop].partition_point(|e| e.lits[d] == l);
            let child = self.build(i, j, d + 1);
            let n = &self.nodes[child as usize];
            min_len = min_len.min(n.min_len);
            range = hull(range, n.range);
            edges.push((l, child));
            i = j;
        }
        let start = code(self.edges.len());
        self.edges.extend(edges);
        let id = code(self.nodes.len());
        self.nodes.push(Node {
            first: code(first),
            depth: code(d),
            range,
            min_len,
            terminal,
            start,
            end: code(self.edges.len()),
        });
        id
    }

    pub fn find(&self, k: u32, q: &mut Vec<u32>) -> Option<(u32, Id)> {
        for l in q.iter_mut() {
            *l = self.rank[*l as usize];
        }
        q.retain(|l| *l != NONE);
        q.sort_unstable();
        q.dedup();

        let mut best = (NONE, (0, 0));
        for &d in &self.levels {
            if let Some(&root) = self.roots.get(&(d, k >> d)) {
                self.visit(root, 0, k, q, &mut best);
            }
        }
        (best.0 != NONE).then_some(best)
    }

    fn visit(&self, id: u32, shared: u32, k: u32, mut q: &[u32], best: &mut (u32, Id)) {
        let n = &self.nodes[id as usize];
        if n.min_len >= best.0 || (n.min_len - shared) as usize > q.len() || !n.range.contains(k) {
            return;
        }

        for &l in &self.entries[n.first as usize].lits[shared as usize..n.depth as usize] {
            let Ok(i) = q.binary_search(&l) else { return };
            q = &q[i + 1..];
        }
        for t in n.terminal {
            if t == NONE {
                break;
            }
            let e = &self.entries[t as usize];
            if e.range.contains(k) {
                *best = (n.depth, e.id);
                return;
            }
        }
        let mut es = &self.edges[n.start as usize..n.end as usize];
        while let (Some(&(l, child)), Some(&x)) = (es.first(), q.first()) {
            if l == x {
                self.visit(child, n.depth + 1, k, &q[1..], best);
                q = &q[1..];
                es = &es[1..];
            } else if l < x {
                es = &es[es.partition_point(|&(a, _)| a < x)..];
            } else {
                q = &q[q.partition_point(|&a| a < l)..];
            }
        }
    }
}
