use super::*;
use crate::relational_algebra::Table;

/// Unsorted log used to build sparse claims (event tables). One log per
/// reason (all rows justify by the same rule(s), possibly with varying
/// moves). Key is claim token.
#[derive(Clone, Debug)]
pub struct Log {
    pub keys: Column,
    pub ranks: Column,
    pub payload: Column,
}

impl Log {
    pub fn new(w: usize, rank_w: usize, payload_w: usize) -> Self {
        Self { keys: Column::new(w), ranks: Column::new(rank_w), payload: Column::new(payload_w) }
    }
    pub fn push(&mut self, key: &Bv, rank: usize, payload: &Bv) {
        let w = self.ranks.w();
        assert!(crate::relational_algebra::bits(rank) <= w);
        self.keys.push(key);
        self.ranks.push(&Bv::new(w, rank));
        self.payload.push(payload);
    }
}

/// Lookup in a sparse map key → rank + payload.
#[derive(Clone, Copy, Debug)]
pub struct Sparse {
    pub keys: Table,
    pub ranks: Table,
    pub payload: Table,
}

impl Sparse {
    pub fn len(self) -> usize {
        self.keys.n()
    }
    pub fn is_empty(self) -> bool {
        self.len() == 0
    }
    pub fn w(self) -> usize {
        self.keys.w()
    }
    pub fn has(self, k: Tm) -> Tm {
        self.keys.has(k)
    }
    pub fn rank(self, k: Tm) -> Tm {
        self.ranks.row(self.keys.rank(k))
    }
    pub fn payload(self, k: Tm) -> Tm {
        self.payload.row(self.keys.rank(k))
    }
    pub fn claim(self, pred: &str, priority: u32, guard: Tm, effect: Tm) -> Claim {
        let ix = Tm::var(self.w(), 1);
        Claim {
            pred: pred.into(),
            ix_w: ix.w(),
            rank: self.rank(ix),
            priority,
            valid: self.has(ix),
            guard,
            effect,
        }
    }
}

impl<'a> Pack<'a> {
    /// Build a sparse table from a log, selecting minimum rank then first
    /// observation per key. Filters to previous demand if compacting.
    pub fn sparse(&self, name: &str, log: &Log) -> Sparse {
        let n = log.keys.len();
        assert_eq!(log.ranks.len(), n);
        assert_eq!(log.payload.len(), n);
        let ids =
            (0..n).filter(|&i| self.prev().is_none_or(|d| d.contains(name, &log.keys.get(i))));
        let mut sorted: Vec<_> = ids.collect();
        log.keys.sort(&mut sorted);
        let mut keep = Vec::<usize>::new();
        for i in sorted {
            if let Some(j) = keep.last_mut() {
                if log.keys.cmp_at(*j, i).is_eq() {
                    if log.ranks.cmp_at(i, *j).is_lt() {
                        *j = i;
                    }
                    continue;
                }
            }
            keep.push(i);
        }
        Sparse {
            keys: Table::lit(log.keys.select(&keep)),
            ranks: Table::lit(log.ranks.select(&keep)),
            payload: Table::lit(log.payload.select(&keep)),
        }
    }
}
