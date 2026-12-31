use super::*;
mod set;
pub use set::TokenSet;

/// Demanded claim indices by name; missing entry means empty.
#[derive(Default, Clone)]
pub struct Demand {
    sets: BTreeMap<String, TokenSet>,
}

impl Demand {
    pub fn entries(&self) -> &BTreeMap<String, TokenSet> {
        &self.sets
    }
    pub fn len(&self, name: &str) -> usize {
        self.sets.get(name).map_or(0, TokenSet::len)
    }
    pub fn contains(&self, name: &str, x: &Bv) -> bool {
        self.sets.get(name).is_some_and(|s| s.contains(x))
    }
    pub fn sorted(&self, name: &str, w: usize) -> Column {
        if let Some(s) = self.sets.get(name) {
            assert_eq!(s.w(), w);
            s.sorted()
        } else {
            Column::new(w)
        }
    }
    pub fn set_mut(&mut self, name: &str, w: usize) -> &mut TokenSet {
        let s = self.sets.entry(name.into()).or_insert_with(|| TokenSet::new(w));
        assert_eq!(s.w(), w);
        s
    }
}

/// Scheduler priority + claim name.
#[derive(Clone, Debug, Ord, PartialOrd, Eq, PartialEq)]
pub struct BatchId {
    pub rank: Bv,
    pub priority: u32,
    pub name: String,
}

/// Backward demand slicing. Automatically for each newly demanded token
/// (once), demand sufficient tokens to justify it according to a planner on
/// its proof query, or according to a user callback.
///
/// Queue order highest rank and priority first. Replies of higher rank and
/// priority ignored (could come from overapproximate planner support).
pub struct BackwardPass<'a> {
    pack: &'a Pack<'a>,
    seen: Demand, // includes queued
    rank: BTreeMap<String, crate::relational_algebra::Program>,
    todo: BTreeMap<BatchId, Column>,
    auto: BTreeMap<String, Auto>,
}

struct Auto {
    dests: Vec<Option<String>>,
    query: crate::joins::Prepared,
}

impl Auto {
    fn new(b: Builder) -> Self {
        Auto {
            query: b.query().prepare(b.ix()),
            dests: b
                .origins()
                .iter()
                .map(
                    |origin| {
                        if let Origin::Claim(_, name, _) = origin {
                            Some(name.clone())
                        } else {
                            None
                        }
                    },
                )
                .collect(),
        }
    }

    fn run(&mut self, xs: &Column) -> Result<Vec<(String, Column)>, crate::joins::Error> {
        let ys = self.query.support(xs)?;
        assert_eq!(self.dests.len(), ys.len());
        Ok(self
            .dests
            .iter()
            .zip(ys)
            .filter_map(|(name, y)| Some((name.as_ref()?.clone(), y)))
            .collect())
    }
}

impl<'a> BackwardPass<'a> {
    pub fn new(pack: &'a Pack<'a>) -> Self {
        Self {
            pack,
            seen: Demand::default(),
            rank: BTreeMap::new(),
            todo: BTreeMap::new(),
            auto: BTreeMap::new(),
        }
    }

    fn push(&mut self, name: &str, xs: &Column, max: Option<&BatchId>) {
        let c = self.pack.problem().claim(name);
        let w = c.ix_w;
        let priority = c.priority;
        assert_eq!(xs.w(), w);
        if xs.len() == 0 {
            return;
        }

        let prog = self.rank.entry(name.into()).or_insert_with(|| {
            let mut outputs = vec![c.valid, c.rank];
            // Can replace a memo demand with a stronger one (canonical
            // earlier-rank token), since compact uses earliest per key.
            if let Some((token, rank)) = self.pack.memo_forward(name) {
                outputs[1] = rank;
                outputs.push(token);
            }
            crate::relational_algebra::Program::new(&[c.ix()], &outputs)
        });
        let cols = prog.eval(xs.len(), &[xs]);
        let seen = self.seen.set_mut(name, w);
        let mut fresh: BTreeMap<Bv, Column> = BTreeMap::new();
        for i in 0..xs.len() {
            if cols[0].word(i, 0) == 0 {
                continue;
            }
            let rank = cols[1].get(i);
            if max.is_some_and(|m| (&rank, priority) > (&m.rank, m.priority)) {
                continue;
            }
            let x = cols.get(2).unwrap_or(xs).get(i);
            if seen.insert(&x) {
                fresh.entry(rank).or_insert_with(|| Column::new(w)).push(&x);
            }
        }
        for (rank, ys) in fresh {
            let entry = self
                .todo
                .entry(BatchId { rank, priority, name: name.into() })
                .or_insert_with(|| Column::new(w));
            if entry.len() == 0 {
                *entry = ys;
            } else {
                entry.append(&ys);
            }
        }
    }

    /// Seed demands (invalid tokens ignored).
    pub fn seed(&mut self, name: &str, xs: &Column) {
        self.push(name, xs, None);
    }

    /// Seed for a goal (or any other ix_w=0 claim).
    pub fn goal(&mut self, name: &str) {
        self.seed(name, &Column::from_fn(0, 1, |_| Bv::zero(0)));
    }

    pub fn peek(&self) -> Option<(&BatchId, &Column)> {
        self.todo.last_key_value()
    }

    pub fn into_seen(self) -> Demand {
        self.seen
    }

    /// Run one callback or planner step for the highest-priority batch in queue.
    pub fn step(&mut self) -> Result<bool, crate::joins::Error> {
        let Some((id, xs)) = self.todo.last_key_value() else {
            return Ok(false);
        };
        let ys = if let Some(cb) = self.pack.custom.get(&id.name) {
            cb(self.pack, id, xs)
        } else {
            self.auto
                .entry(id.name.clone())
                .or_insert_with(|| Auto::new(self.pack.build(&id.name)))
                .run(xs)?
        };
        let (id, _) = self.todo.pop_last().unwrap();
        for (name, col) in ys {
            self.push(&name, &col, Some(&id));
        }
        Ok(true)
    }
}
