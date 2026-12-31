//! Exact bounded cache. The first-failure threshold result is valid
//! throughout [winner threshold, query threshold]. This depends on the
//! memo contract: predicates don't depend on rank; nested memo winners
//! have the same property.

use super::*;
use std::cell::RefCell;

pub(super) struct Winner {
    decision: crate::relational_algebra::Decision,
    rw: usize,
    cache: RefCell<Cache>,
}

const CAP: usize = 1 << 18;
const CHUNK: usize = 2048;

struct Cache {
    limbs: usize,
    rank_mask: u64,
    // CAP rows. Direct mapped. Key = token with rank field cleared.
    // Value = max query rank and output (None or min query rank).
    // Special markers for empty row or for not-yet-evaluated items.
    data: Vec<u64>,
    // scratch
    misses: Vec<(usize, usize)>, // (input index, slot)
    out: Vec<u64>,
    tmp: Vec<u64>,
}

const SPECIAL: u64 = 1 << 63;
const EMPTY: u64 = u64::MAX;
const NONE: u64 = SPECIAL;
// Pending / result-by-reference: SPECIAL+1+index.

impl Winner {
    pub(super) fn new(
        decision: crate::relational_algebra::Decision,
        width: usize,
        rw: usize,
    ) -> Self {
        let limbs = width.div_ceil(64);
        Self {
            decision,
            rw,
            cache: RefCell::new(Cache {
                limbs,
                rank_mask: (1 << rw) - 1,
                data: vec![EMPTY; CAP * (limbs + 2)],
                out: vec![],
                misses: vec![],
                tmp: vec![0; limbs],
            }),
        }
    }

    pub(super) fn run(&self, xs: &Column) -> Column {
        let cache = &mut *self.cache.borrow_mut();
        let mut col = Column::with_capacity(self.rw + 1, xs.len());
        for off in (0..xs.len()).step_by(CHUNK) {
            let n = CHUNK.min(xs.len() - off);
            cache.batch(xs, off, n, &self.decision);
            for &v in &cache.out {
                let r = if v <= SPECIAL { v } else { cache.out[(v - SPECIAL - 1) as usize] };
                let word = if r == NONE { 0 } else { (1 << self.rw) | r };
                col.push(&Bv::from_fn(self.rw + 1, |_| word));
            }
        }
        col
    }
}

impl Cache {
    fn get(&mut self, xs: &Column, i: usize, here: usize) -> u64 {
        for (j, w) in self.tmp.iter_mut().enumerate() {
            *w = xs.word(i, j);
        }
        let r = self.tmp[0] & self.rank_mask;
        self.tmp[0] ^= r;

        // hash -> slot
        let mut h = 0u64;
        for &w in &self.tmp {
            h = (h ^ (w.rotate_left(27) ^ w)).wrapping_mul(0x9e3779b97f4a7c15);
            h ^= h >> 29;
        }
        let begin = (h as usize & (CAP - 1)) * (self.limbs + 2);
        let row = &mut self.data[begin..begin + self.limbs + 2];
        let max = row[1];
        let v = row[0];
        if v != EMPTY
            && (r == max || (r < max && (v == NONE || v <= r)))
            && row[2..] == self.tmp[..]
        {
            return v;
        }

        self.misses.push((here, begin));
        row[0] = SPECIAL + 1 + here as u64;
        row[1] = r;
        row[2..].copy_from_slice(&self.tmp);
        row[0]
    }

    fn batch(
        &mut self,
        xs: &Column,
        off: usize,
        n: usize,
        d: &crate::relational_algebra::Decision,
    ) {
        self.misses.clear();
        self.out.clear();
        for j in 0..n {
            let v = self.get(xs, off + j, j);
            self.out.push(v);
        }
        if self.misses.is_empty() {
            return;
        }
        let subset;
        let col = if self.misses.len() == xs.len() {
            xs
        } else {
            subset = xs.select(&self.misses.iter().map(|x| off + x.0).collect::<Vec<_>>());
            &subset
        };
        d.eval(col.len(), &[col], |i, result| {
            let (j, begin) = self.misses[i];
            let v = match result {
                Some((_, Some(x))) => x.word(0),
                Some((_, None)) => 0,
                None => NONE,
            };
            self.out[j] = v;
            if self.data[begin] == SPECIAL + 1 + j as u64 {
                self.data[begin] = v;
            }
        });
    }
}
