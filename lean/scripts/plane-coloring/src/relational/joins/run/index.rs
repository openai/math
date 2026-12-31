//! Cached indices for right scans in support execution.
//!
//! Many queries (and branches) reuse scans. Share when we can:
//! * normalize key and predicates;
//! * also share identical results.
//!
//! Weak cache lifetime: not holding on to data after Prepared objects
//! are released. Assumes a single-threaded deterministic driver (as
//! elsewhere, with thread-local RA arenas).

use crate::joins::{Error, quick::norm};
use crate::relational_algebra::{Bv, Column, Decision, Tm, bits};
use std::{
    cell::RefCell,
    collections::HashMap,
    hash::{BuildHasher, RandomState},
    rc::{Rc, Weak},
};

/// Scan positions sorted by key (stable), with small index
/// over the distinct keys.
#[derive(Hash, Eq, PartialEq)]
pub(super) struct Index {
    keys: Column,
    positions: Column,
    starts: Option<Column>, // omitted for unique keys
}

#[derive(Hash, Eq, PartialEq)]
struct Spec {
    n: usize,
    key: Tm,
    checks: Vec<Tm>, // sorted unique
}

#[derive(Default)]
struct Cache {
    scans: HashMap<Spec, Weak<Index>>,
    content: HashMap<u64, Vec<Weak<Index>>>,
    hash: RandomState,
}

thread_local! {
    static CACHE: RefCell<Cache> = RefCell::default();
}

impl Cache {
    fn intern(&mut self, index: Index) -> Rc<Index> {
        let h = self.hash.hash_one(&index);
        let bucket = self.content.entry(h).or_default();
        bucket.retain(|w| w.strong_count() != 0);
        for w in bucket.iter() {
            if let Some(rc) = w.upgrade()
                && *rc == index
            {
                return rc;
            }
        }
        let rc = Rc::new(index);
        bucket.push(Rc::downgrade(&rc));
        rc
    }
}

pub(super) fn scan(n: usize, w: usize, key: Tm, checks: Vec<Tm>) -> Rc<Index> {
    let iw = bits(n.saturating_sub(1));
    assert!(iw <= w);
    let v = Tm::var(iw, 0);
    let x = v.resize(w);
    let mut sub = Tm::subst_fn(|_| x);

    let key = norm(sub(key));
    let mut unique = std::collections::BTreeSet::new();
    let mut tests = vec![];
    for c in checks {
        let t = norm(sub(c));
        if t != Tm::bool(true) && unique.insert(t) {
            tests.push((t, None));
        }
    }
    let spec = Spec { n, key, checks: unique.into_iter().collect() };

    CACHE.with_borrow_mut(|cache| {
        if let Some(rc) = cache.scans.get(&spec).and_then(Weak::upgrade) {
            return rc;
        }

        // If passes all checks, ask for the key.
        tests.push((Tm::bool(false), Some(key)));
        let mut keys = Column::new(key.w());
        let mut positions = Column::new(iw);
        Decision::new(&[v], &tests).scan(n, |i, out| {
            if let Some(k) = out.unwrap().1 {
                keys.push(&k);
                positions.push(&Bv::new(iw, i));
            }
        });
        let rc = cache.intern(Index::new(keys, positions));
        cache.scans.insert(spec, Rc::downgrade(&rc));
        rc
    })
}

impl Index {
    fn new(keys: Column, positions: Column) -> Self {
        let ids = keys.argsort();
        let positions = positions.select(&ids);
        let mut starts = Column::new(bits(ids.len()));
        let mut representatives = vec![];
        for (i, &j) in ids.iter().enumerate() {
            if i == 0 || !keys.cmp_at(ids[i - 1], j).is_eq() {
                starts.push(&Bv::new(starts.w(), i));
                representatives.push(j);
            }
        }
        let starts = (representatives.len() != ids.len()).then_some(starts);
        Self { keys: keys.select(&representatives), positions, starts }
    }

    pub(super) fn len(&self) -> usize {
        self.positions.len()
    }

    fn start(&self, i: usize) -> usize {
        if i == self.keys.len() {
            self.len()
        } else if let Some(starts) = &self.starts {
            starts.word(i, 0) as usize
        } else {
            i
        }
    }

    fn find(&self, c: &Column, r: usize) -> Option<usize> {
        let (mut a, mut b) = (0, self.keys.len());
        'search: while a < b {
            let i = a + (b - a) / 2;
            for j in (0..self.keys.w().div_ceil(64)).rev() {
                let (x, y) = (c.word(r, j), self.keys.word(i, j));
                if x != y {
                    if x < y {
                        b = i;
                    } else {
                        a = i + 1;
                    }
                    continue 'search;
                }
            }
            return Some(i);
        }
        None
    }

    pub(super) fn join(
        &self,
        left: &Column,
        max: usize,
        w: usize,
    ) -> Result<(Vec<usize>, Column), Error> {
        assert_eq!(left.w(), self.keys.w());
        let mut ids = vec![];
        let mut right = Column::new(w);
        for i in 0..left.len() {
            let Some(k) = self.find(left, i) else {
                continue;
            };
            for j in self.start(k)..self.start(k + 1) {
                if ids.len() == max {
                    return Err(Error::Other(format!(
                        "join exceeded {max} rows (input {} and {})",
                        left.len(),
                        self.len()
                    )));
                }
                ids.push(i);
                right.push(&Bv::new(w, self.positions.word(j, 0) as usize));
            }
        }
        Ok((ids, right))
    }
}
