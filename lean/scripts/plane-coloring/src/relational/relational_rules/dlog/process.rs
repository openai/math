//! Replay (for diagnostics) and extract backwards slice.
//! Does not certify the result; see emit and the Lean proof generator.

use super::*;
use std::collections::HashMap;

type Id = usize;

struct Fact {
    rule: usize,
    row: usize,
    key: Bv,
    depth: usize,
}

#[derive(Default)]
struct Facts {
    list: Vec<Fact>,
    /// Citations (ids), flattened over facts in premise order.
    links: Vec<Id>,
    offsets: Vec<usize>,
}

impl Facts {
    fn deps(&self, id: Id) -> &[Id] {
        &self.links[self.offsets[id]..*self.offsets.get(id + 1).unwrap_or(&self.links.len())]
    }
}

struct Batch<'a> {
    name: &'a str,
    rule: &'a Forward,
    rows: &'a Rows,
    /// Evaluator built on first use.
    prog: Option<Program>,
    start: usize,
    stop: usize,
    vals: Vec<Column>,
}

impl Batch<'_> {
    fn chunk(&mut self, step: usize, which: &mut [(usize, usize)], b: usize) {
        self.start = self.stop;
        while self.stop < self.rows.order.len() {
            if self.rows.order[self.stop] >= step + which.len() {
                break;
            }
            which[self.rows.order[self.stop] - step] = (b, self.stop);
            self.stop += 1;
        }
        self.vals.clear();
        if self.stop == self.start {
            return;
        }

        let prog = self.prog.get_or_insert_with(|| {
            let mut outputs: Vec<_> = self
                .rule
                .premises
                .iter()
                .map(|p| match p {
                    Premise::Scalar(t) => *t,
                    Premise::Atom(a) => a.key,
                })
                .collect();
            outputs.push(self.rule.concl.key);
            Program::new(&[Tm::var(self.rows.args.w(), 0)], &outputs)
        });
        let n = self.stop - self.start;
        self.vals = prog.eval(n, &[&self.rows.args.slice(self.start, n)]);
    }
}

impl Log {
    fn replay(&self, goal: Option<&str>) -> (Facts, Option<Id>) {
        let mut batches: Vec<_> = self
            .logs
            .iter()
            .map(|(name, rows)| Batch {
                name,
                rule: &self.inst.forwards[name],
                rows,
                prog: None,
                start: 0,
                stop: 0,
                vals: vec![],
            })
            .collect();
        // Never iterated for emission.
        let mut by: BTreeMap<_, HashMap<Bv, Id>> =
            self.inst.schema.preds.keys().map(|k| (k.as_str(), HashMap::new())).collect();
        let mut facts = Facts::default();
        const CHUNK: usize = 1 << 16;
        for step in (0..self.steps).step_by(CHUNK) {
            let mut which = vec![(usize::MAX, 0); CHUNK.min(self.steps - step)];
            for (b, batch) in batches.iter_mut().enumerate() {
                batch.chunk(step, &mut which, b);
            }
            for (rule, row) in which {
                let b = &batches[rule];
                let local = row - b.start;
                let off = facts.links.len();
                let mut depth = 0;
                for (i, p) in b.rule.premises.iter().enumerate() {
                    let value = b.vals[i].get(local);
                    let here = || {
                        format!(
                            "step {} ({} row {row} args {:?}) premise {i}",
                            b.rows.order[row],
                            b.name,
                            b.rows.args.get(row)
                        )
                    };
                    match p {
                        Premise::Scalar(_) => assert!(value.to_bool(), "{} false", here()),
                        Premise::Atom(a) => {
                            let Some(&id) = by[&a.pred.as_str()].get(&value) else {
                                panic!("{} missing {} {value:?}", here(), a.pred)
                            };
                            facts.links.push(id);
                            depth = depth.max(facts.list[id].depth + 1);
                        }
                    }
                }

                let key = b.vals.last().unwrap().get(local);
                let map = by.get_mut(b.rule.concl.pred.as_str()).unwrap();
                let id = facts.list.len();
                if *map.entry(key.clone()).or_insert(id) == id {
                    facts.list.push(Fact { rule, row, key, depth });
                    facts.offsets.push(off);
                } else {
                    facts.links.truncate(off);
                }
            }
        }
        (facts, goal.and_then(|g| by[g].get(&Bv::zero(0)).copied()))
    }
}

/// One block in a backwards slice; refs are local indices per predicate,
/// one pointer column per atom premise (in order).
pub(super) struct Block {
    pub name: String,
    pub rule: Forward,
    pub args: Column,
    pub refs: Vec<Column>,
}

pub(super) struct Family {
    pub pred: String,
    pub key: Column,
    pub rank: Column,
    pub blocks: Vec<Block>,
}

impl Log {
    pub(super) fn slice(self, goal: &str) -> Vec<Family> {
        assert_eq!(self.inst.schema.w(goal), 0, "expected nullary goal");
        let (facts, id) = self.replay(Some(goal));
        let Some(goal_id) = id else { panic!("goal {goal} not proved") };

        // Select the dependency-closed slice we need.
        let mut keep = vec![false; facts.list.len()];
        keep[goal_id] = true;
        for id in (0..keep.len()).rev() {
            if keep[id] {
                for &dep in facts.deps(id) {
                    keep[dep] = true;
                }
            }
        }
        let mut kept = 0;
        let mut blocks: Vec<_> =
            self.logs.into_iter().map(|(name, rows)| (name, rows, vec![])).collect();
        for (id, wanted) in keep.into_iter().enumerate() {
            if wanted {
                blocks[facts.list[id].rule].2.push(id);
                kept += 1;
            }
        }

        let depth = facts.list[goal_id].depth;
        let rank_w = bits(depth);
        eprintln!(
            "forward steps {} distinct {} needed {kept} depth {depth}",
            self.steps,
            facts.list.len()
        );

        // Assign per-predicate indices; blocks contiguous by rule,
        // currently preserving discovery order within each block.
        let mut pos = vec![usize::MAX; facts.list.len()];
        let mut sizes = BTreeMap::<String, usize>::new();
        blocks.retain(|(_, _, ids)| !ids.is_empty());
        blocks.sort_by_key(|(_, _, ids)| std::cmp::Reverse(ids.len()));
        for (name, _, ids) in &blocks {
            let end = sizes.entry(self.inst.forwards[name].concl.pred.clone()).or_default();
            for &id in ids {
                pos[id] = *end;
                *end += 1;
            }
        }
        let mut families: BTreeMap<_, _> = sizes
            .iter()
            .map(|(p, &n)| {
                (
                    p.clone(),
                    Family {
                        pred: p.clone(),
                        key: Column::with_capacity(self.inst.schema.w(p), n),
                        rank: Column::with_capacity(rank_w, n),
                        blocks: vec![],
                    },
                )
            })
            .collect();
        for (name, rows, ids) in blocks {
            let rule = self.inst.forwards[&name].clone();
            let family = families.get_mut(&rule.concl.pred).unwrap();
            let n = ids.len();
            eprintln!("  {name} {n}/{} -> {}", rows.args.len(), family.pred);
            let mut args = Column::with_capacity(rows.args.w(), n);
            let mut refs: Vec<_> = rule
                .premises
                .iter()
                .filter_map(|p| {
                    if let Premise::Atom(a) = p {
                        Some(Column::with_capacity(bits(sizes[&a.pred]), n))
                    } else {
                        None
                    }
                })
                .collect();

            for id in ids {
                let fact = &facts.list[id];
                family.key.push(&fact.key);
                family.rank.push(&Bv::new(rank_w, fact.depth));
                args.push(&rows.args.get(fact.row));
                for (col, &dep) in refs.iter_mut().zip(facts.deps(id)) {
                    col.push(&Bv::new(col.w(), pos[dep]));
                }
            }
            family.blocks.push(Block { name, rule, args, refs });
        }
        families.into_values().collect()
    }
}
