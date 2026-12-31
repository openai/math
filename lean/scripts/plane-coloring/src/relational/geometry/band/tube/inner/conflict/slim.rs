//! Slice proof DAG. Not every bit of each bundle was needed.
//! Route requirements backwards and collapse overproofs.

use super::*;

pub enum Step<L> {
    Leaf(L),
    Merge(Id, Id),
}

pub struct Item<L> {
    pub stage: I,
    pub clause: Clause,
    pub step: Step<L>,
}

pub trait Refs {
    /// References to earlier plain clauses
    fn links(&mut self) -> &mut [Id];
}

struct Plan {
    need: Vec<Mask>,
    skip: Vec<Id>, // collapse through single child
}

impl Plan {
    fn split<L>(&mut self, log: &log::Log<L>, i: I, p: I, l: Id, r: Id) {
        let m = self.need[i];
        let [x, y] = [l, r].map(|i| log.clause(i).for_pivot(p));
        assert_eq!(m & !(x | y), 0);

        if m & !x == 0 {
            self.more(log, l, m);
            self.skip[i] = l;
        } else if m & !y == 0 {
            self.more(log, r, m);
            self.skip[i] = r;
        } else {
            // Prefer a child where the needed bits are already
            // required. Otherwise prefer left.
            let right = m & (!x | y & self.need[r as I]);
            self.more(log, l, m ^ right);
            self.more(log, r, right);
        }
    }

    fn more<L>(&mut self, log: &log::Log<L>, i: Id, m: Mask) {
        self.need[i as I] |= if log.clause(i).mask == ALL { ALL } else { m };
    }
}

impl<L: Clone + Refs> Engine<L> {
    /// Prune to given root plain clauses, updating indices.
    /// Plain references may become stronger (subcube); leaves preserved
    /// except for reference updates.
    pub fn slim(self, roots: &mut [Id]) -> Vec<Item<L>> {
        slim(self.into_log(), roots)
    }
}

fn slim<L: Clone + Refs>(mut log: log::Log<L>, roots: &mut [Id]) -> Vec<Item<L>> {
    let n = log.nodes.len();
    let mut plan = Plan { need: vec![0; n], skip: vec![NONE; n] };
    for &i in roots.iter() {
        plan.need[i as I] = ALL;
    }

    let mut size = 0;
    for i in (0..n).rev() {
        if plan.need[i] == 0 {
            continue;
        }
        let node = log.nodes[i];
        if node.l == NONE {
            for j in log.leaves[node.r as I].links() {
                plan.need[*j as I] = ALL;
            }
        } else {
            plan.split(&log, i, node.pivot(), node.l, node.r);
        }
        if plan.skip[i] == NONE {
            size += 1;
        }
    }

    let mut out: Vec<Item<L>> = Vec::with_capacity(size);
    let mut v = vec![NONE; n];
    let mut k = 0;
    for (i, &node) in log.nodes.iter().enumerate() {
        if plan.need[i] == 0 {
            continue;
        }
        if plan.skip[i] != NONE {
            v[i] = v[plan.skip[i] as I];
            continue;
        }
        let mut clause = log.clause(id(i));
        let step = if node.l == NONE {
            let mut leaf = log.leaves[node.r as I].clone();
            for j in leaf.links() {
                *j = v[*j as I];
                assert_eq!(out[*j as I].clause.mask, ALL);
            }
            Step::Leaf(leaf)
        } else {
            let l = v[node.l as I];
            let r = v[node.r as I];
            clause.mask = out[l as I].clause.for_pivot(clause.pivot)
                | out[r as I].clause.for_pivot(clause.pivot);
            Step::Merge(l, r)
        };
        assert_eq!(plan.need[i] & !clause.mask, 0);
        while k + 1 < log.stages.len() && log.stages[k + 1].0 <= i {
            k += 1;
        }
        v[i] = id(out.len());
        out.push(Item { stage: log.stages[k].1, clause, step });
    }
    for j in roots {
        *j = v[*j as I];
    }
    out
}
