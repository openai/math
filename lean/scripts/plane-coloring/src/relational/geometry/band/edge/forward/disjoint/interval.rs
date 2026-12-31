//! Interval directory for both-vote.
//!
//! Slots enumerate canonical ports in BFS order. Each slot covers its
//! inclusive interval in a DFS numbering of terminal ports of that type.
//! All child ranges are contiguous in the slot order.

use super::*;

#[derive(Clone)]
pub struct Slot {
    pub p: Port,
    pub lo: usize,
    pub hi: usize,
    pub children: std::ops::Range<usize>,
    pub parent: Option<usize>,
}

pub struct Ports {
    pub slots: Vec<Slot>,
    pub roots: [usize; 4],

    // Map port → flat ID → slot.
    map: Flat,
    order: Vec<usize>,
}

struct Flat {
    ctx: Vec<(usize, usize)>, // group, base
    rep: Vec<Vec<G>>,
    canon: Vec<Vec<usize>>, // representative index
    len: usize,
}

impl Flat {
    fn new(f: &NodeData) -> Self {
        let mut rep = vec![];
        let mut canon = vec![];
        let mut ctx = vec![];
        let mut len = 0;
        for e in &f.entries {
            if e.grp == rep.len() {
                let cos = Coset::new(e.t, &e.sym);
                let mut ids = vec![0; 2048];
                for &g in &ty(e.t).sym {
                    ids[g.0] = cos.gs.iter().position(|&h| h == cos.norm(g)).unwrap();
                }
                canon.push(ids);
                rep.push(cos.gs);
            }
            ctx.push((e.grp, len));
            len += rep[e.grp].len();
        }
        Self { ctx, rep, canon, len }
    }

    fn id(&self, i: usize, g: G) -> usize {
        let (t, base) = self.ctx[i];
        base + self.canon[t][g.0]
    }
}

impl Ports {
    /// For canonical ports.
    pub fn slot(&self, p: Port) -> usize {
        let j = self.order[self.map.id(p.i, p.g)];
        assert!(self.slots[j].p == p);
        j
    }

    pub fn new(f: &NodeData) -> Self {
        let map = Flat::new(f);
        let mut slots = Vec::with_capacity(map.len);
        let mut order = vec![0; map.len];

        // Adjacency indexed by flat ID; BFS expand.
        {
            let mut children = vec![vec![]; map.len];
            for (i, e) in f.entries.iter().enumerate() {
                if let Some(q) = e.parent {
                    for &g in &map.rep[e.grp] {
                        children[map.id(q, g)].push(Port { i, g });
                    }
                }
            }
            let new = |p, parent| Slot { p, lo: 0, hi: 0, children: 0..0, parent };
            for i in 0..4 {
                slots.push(new(Port { i, g: ID }, None));
            }
            for j in 0..map.len {
                let p = slots[j].p;
                let id = map.id(p.i, p.g);
                order[id] = j;
                let start = slots.len();
                slots
                    .extend(std::mem::take(&mut children[id]).into_iter().map(|q| new(q, Some(j))));
                slots[j].children = start..slots.len();
            }
            assert_eq!(slots.len(), map.len);
        }

        // hi first leaf-count; second pass absolute intervals.
        for j in (0..slots.len()).rev() {
            slots[j].hi = slots[j].children.clone().map(|k| slots[k].hi).sum::<usize>().max(1);
        }
        for j in 0..slots.len() {
            let mut pos = slots[j].lo;
            slots[j].hi = pos + slots[j].hi - 1;
            for k in slots[j].children.clone() {
                slots[k].lo = pos;
                pos += slots[k].hi;
            }
        }
        Self { slots, roots: [0, 1, 2, 3], map, order }
    }
}

/// Slot, breadth-first checks and coset successor hints for Both.Directory.
/// Uses the last frontier (all leaves).
pub fn dictionary(f: &NodeData, args: &mut crate::relational_rules::Args) {
    use crate::relational_algebra::{Bv, Column, Table, Tm};

    let z = Ports::new(f);
    let len = z.slots.len();
    if len >= 1 << 24 {
        // For testing alternate schedules without Both. The coverage
        // obligations can't be proved in this case.
        eprintln!("WARNING Both dictionary unavailable ({len} slots)");
        return;
    }

    args.scalars.insert("bothCount".into(), Tm::nat(24, len));
    args.scalars.insert("bothEpoch".into(), Tm::ones(24));
    let mut add = |name: &str, c| {
        args.tables.insert(name.into(), Table::lit(c));
    };
    let num = |n| Bv::new(24, n);
    let grp = |n| Bv::new(10, n);
    let ty = |n| Bv::new(2, n);
    let gi = |g: G| Bv::new(11, g.0);

    let mut step = vec![[ID; 2]; z.map.rep.len() << 11];
    let id = |k: usize, g: G| (k << 11) | g.0;
    for (k, rep) in z.map.rep.iter().enumerate() {
        let mut gs = rep.clone();
        gs.sort();
        assert_eq!(gs[0].0, 0);
        for w in gs.windows(2) {
            step[id(k, w[1])][0] = w[0];
            step[id(k, w[0])][1] = w[1];
        }
    }
    add("bothSteps", Column::from_fn(22, step.len(), |i| Bv::pack(&step[i].map(gi))));

    add("bothBounds", Column::from_fn(24, 4, |t| num(z.slots[z.roots[t]].hi)));
    add(
        "bothInfo",
        Column::from_fn(71, f.entries.len(), |i| {
            let e = &f.entries[i];
            let j = e.parent.unwrap_or(i);
            let first = z.slot(Port { i, g: ID });
            Bv::pack(&[
                Bv::new(1, e.children.is_none() as usize),
                num(first),
                ty(e.t),
                grp(e.grp),
                num(j),
                grp(f.entries[j].grp),
            ])
        }),
    );
    add(
        "bothSlots",
        Column::from_fn(133, len, |j| {
            let s = &z.slots[j];
            let Port { i, g } = s.p;
            let e = &f.entries[i];
            let next =
                if e.children.is_none() { z.slot(Port { i, g: step[id(e.grp, g)][1] }) } else { 0 };
            Bv::pack(&[
                num(i),
                gi(g),
                num(s.lo),
                num(s.hi),
                ty(e.t),
                num(s.parent.unwrap_or(0)),
                num(next),
            ])
        }),
    );
}
