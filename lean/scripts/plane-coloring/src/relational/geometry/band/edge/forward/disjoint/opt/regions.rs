//! Assemble maximal excluded regions on each selector. Re-use regions
//! computed under weaker requirements as much as possible.
//!
//! In retrograde we prioritize avoiding *ray* obstacles, as their
//! downstream angular proofs can be expensive. In compact we already
//! paid for their supporting arguments; instead prioritize sharing
//! and small total number of joins.

use super::*;

#[derive(Clone, Copy)]
struct Piece {
    lo: u32,
    hi: u32,
    proof: u32,
}

enum Node {
    Leaf(Sel, Clip),
    Join(u32, u32),
}

#[derive(Default)]
struct Arena {
    nodes: Vec<Node>,
}

impl Arena {
    fn push(&mut self, n: Node) -> u32 {
        let j = small(self.nodes.len());
        self.nodes.push(n);
        j
    }

    /// Balance joins by interval start address, hoping for more re-use.
    fn fold(&mut self, xs: &[Piece]) -> Piece {
        if xs.len() == 1 {
            return xs[0];
        }
        let bit = (xs[0].lo ^ xs.last().unwrap().lo).ilog2();
        let mid = xs.partition_point(|p| p.lo >> bit & 1 == 0);
        let l = self.fold(&xs[..mid]);
        let r = self.fold(&xs[mid..]);
        let proof = self.push(Node::Join(l.proof, r.proof));
        Piece { lo: l.lo, hi: r.hi, proof }
    }

    /// Maximal clips (disjoint by laminarity), in order.
    fn fresh(&mut self, ports: &Ports, sel: Sel, mut events: Vec<Clip>) -> Vec<Piece> {
        let info = |i: Clip| {
            let x = &ports.slots[i as I];
            (small(x.lo), small(x.hi))
        };
        events.sort_unstable_by_key(|&i| {
            let (a, b) = info(i);
            (a, Reverse(b), i)
        });
        let mut end = 0;
        events
            .into_iter()
            .filter_map(|i| {
                let (lo, hi) = info(i);
                if lo < end {
                    return None;
                }
                end = hi + 1;
                Some(Piece { lo, hi, proof: self.push(Node::Leaf(sel, i)) })
            })
            .collect()
    }

    /// Merge the region lists into maximal connected components,
    /// represented using a shortest chain of pieces (greedy).
    fn components(&mut self, base: &[Piece], pieces: &[Piece]) -> Vec<Piece> {
        if pieces.is_empty() {
            return base.to_vec();
        }
        let mut todo = [base, pieces];
        let mut result = vec![];
        let mut chain: Vec<Piece> = vec![];
        let mut pos = 0;
        loop {
            let mut far: Option<Piece> = None;
            for xs in &mut todo {
                while let Some((&p, more)) = xs.split_first() {
                    if p.lo > pos {
                        break;
                    }
                    *xs = more;
                    if p.hi >= pos && far.is_none_or(|q| p.hi > q.hi) {
                        far = Some(p);
                    }
                }
            }
            if let Some(p) = far {
                chain.push(p);
                pos = p.hi + 1;
            } else {
                if !chain.is_empty() {
                    result.push(self.fold(&chain));
                    chain.clear();
                }
                let Some(min) = todo.iter().filter_map(|xs| xs.first()).map(|p| p.lo).min() else {
                    break;
                };
                pos = min;
            }
        }
        result
    }

    fn mark(&self, seen: &mut [bool], j: u32) {
        if std::mem::replace(&mut seen[j as I], true) {
            return;
        }
        if let Node::Join(u, v) = self.nodes[j as I] {
            self.mark(seen, u);
            self.mark(seen, v);
        }
    }
}

/// Sorted region lists; a given ray also inherits its label's regions.
/// In compact these have already been merged there. In retro we instead
/// keep the ray-specific obstacles separately.
type Lists = HashMap<Sel, Vec<Piece>>;

fn lists(
    a: &mut Arena,
    ports: &Ports,
    e: End,
    qs: &[Query],
    retro: bool,
    events: impl Fn(Sel) -> Vec<Clip>,
) -> Lists {
    let mut rays: Vec<u32> = qs.iter().flatten().copied().collect();
    rays.sort_unstable();
    rays.dedup();
    let bits = a.fresh(ports, Sel::Any, events(Sel::Any));
    let base = a.components(&[], &bits);
    let mut l = Lists::new();
    for x in rays {
        let label = e.label(x);
        let b = l.entry(label).or_insert_with(|| {
            let bits = a.fresh(ports, label, events(label));
            a.components(&base, &bits)
        });
        let ray = Sel::Ray(x);
        let bits = a.fresh(ports, ray, events(ray));
        let v = if retro { bits } else { a.components(b, &bits) };
        l.insert(ray, v);
    }
    l
}

/// Farthest-reaching of the two regions containing pos.
fn step(regions: [&[Piece]; 2], pos: u32) -> Option<Piece> {
    regions
        .into_iter()
        .filter_map(|r| {
            let i = r.partition_point(|p| p.hi < pos);
            r.get(i).filter(|p| p.lo <= pos).copied()
        })
        .max_by_key(|p| (p.hi, Reverse(p.lo)))
}

pub(super) fn pick(
    ports: &Ports,
    e: End,
    qs: &[Query],
    events: impl Fn(Sel) -> Vec<Clip>,
) -> Vec<(Sel, Clip)> {
    let mut a = Arena::default();
    let l = lists(&mut a, ports, e, qs, true, events);
    let mut seen = vec![false; a.nodes.len()];
    let mut chain: Vec<Piece> = vec![];
    for &q in qs {
        let regions = q.map(|x| l[&e.label(x)].as_slice());
        let rays = q.map(|x| l[&Sel::Ray(x)].as_slice());
        chain.clear();
        let mut pos = 0;

        while pos <= e.high {
            let Some(p) = step(regions, pos).or_else(|| step(rays, pos)) else {
                panic!("both failed side {} {q:?} address {pos}", e.side);
            };
            while let Some((&_, earlier)) = chain.split_last() {
                if earlier.last().map_or(0, |x| x.hi + 1) < p.lo {
                    break;
                }
                chain.pop();
            }
            chain.push(p);
            pos = p.hi + 1;
        }
        for p in &chain {
            a.mark(&mut seen, p.proof);
        }
    }
    a.nodes
        .into_iter()
        .zip(seen)
        .filter_map(
            |(n, used)| {
                if let (Node::Leaf(s, id), true) = (n, used) { Some((s, id)) } else { None }
            },
        )
        .collect()
}

pub(super) fn assemble(
    ports: &Ports,
    e: End,
    qs: &[Query],
    events: impl Fn(Sel) -> Vec<Clip>,
    out: &mut packer::DAG,
    s: u32,
) {
    let mut a = Arena::default();
    let l = lists(&mut a, ports, e, qs, false, events);
    let mut roots = vec![];
    let mut chain = vec![];
    for &q in qs {
        // Try to get by with weaker selectors (more potential reuse).
        'try_sel: for mask in 0..4 {
            let regions = from_fn(|i| {
                let sel = if mask >> i & 1 == 0 { e.label(q[i]) } else { Sel::Ray(q[i]) };
                l[&sel].as_slice()
            });
            chain.clear();
            let mut pos = 0;
            while pos <= e.high {
                let Some(p) = step(regions, pos) else {
                    assert_ne!(mask, 3);
                    continue 'try_sel;
                };
                chain.push(p);
                pos = p.hi + 1;
            }
            roots.push(a.fold(&chain).proof);
            break;
        }
    }
    assert_eq!(roots.len(), qs.len());
    let mut seen = vec![false; a.nodes.len()];
    for &u in &roots {
        a.mark(&mut seen, u);
    }

    let mut ids = Vec::with_capacity(a.nodes.len());
    for (n, used) in a.nodes.into_iter().zip(seen) {
        ids.push(match n {
            _ if !used => u32::MAX,
            Node::Leaf(sel, id) => out.terminal(sel, id, s),
            Node::Join(u, v) => out.join(ids[u as I], ids[v as I]),
        });
    }
    for (&q, u) in qs.iter().zip(roots) {
        out.goal(q, ids[u as I]);
    }
}
