//! Rank index for repeated lookups in a large table.
//!
//! Build after enough queries on the table, shared among Programs like
//! materialized map-table data. A cache-conscious 8-ary search tree,
//! storing separators sampled every eight rows; finish in the packed
//! column. Supports non-strict ordering and equal keys. Enable only on
//! sorted tables (required anyway when certifying rank).
use super::*;

#[derive(Clone)]
pub(super) struct Search(Rc<RefCell<State>>);

enum State {
    Waiting(usize),
    Narrow(Index<u64>),
    Wide(Index<u128>),
    Disabled,
}

thread_local! {
    static MEMO: RefCell<HashMap<Table,Search>> = RefCell::default();
}

/// Called directly after compiling the table data; same Table ID implies
/// same data up to forget, which also forgets our memo entry.
pub(super) fn search(t: Table) -> Search {
    MEMO.with_borrow_mut(|m| {
        m.entry(t)
            .or_insert_with(|| {
                let state = if (1..=128).contains(&t.w()) {
                    State::Waiting(t.n() / 32)
                } else {
                    State::Disabled
                };
                Search(Rc::new(RefCell::new(state)))
            })
            .clone()
    })
}

pub(super) fn forget_all() {
    MEMO.with_borrow_mut(|m| m.clear());
}

impl View<'_> {
    pub(super) fn rank(self, z: &mut [u64], ins: &Instr, x: Slot) {
        let t = ins.table.as_ref().unwrap();
        let mut st = ins.rank.as_ref().unwrap().0.borrow_mut();
        if let State::Waiting(wait) = &mut *st {
            *wait = wait.saturating_sub(z.len());
            if *wait == 0 {
                *st = (if t.w() <= 64 {
                    Index::build(t).map(State::Narrow)
                } else {
                    Index::build(t).map(State::Wide)
                })
                .unwrap_or(State::Disabled);
            }
        }
        let (low, high) = (self.limb(x, 0), self.limb(x, 1));
        match &*st {
            State::Narrow(index) => index.run(t, low, high, z),
            State::Wide(index) => index.run(t, low, high, z),
            State::Waiting(_) | State::Disabled => self.rank_slow(z, t, x),
        }
    }
}

trait Key: Ord + Copy {
    const MAX: Self;
    fn pair(low: u64, high: u64) -> Self;
}
impl Key for u64 {
    const MAX: Self = u64::MAX;
    fn pair(low: u64, _: u64) -> Self {
        low
    }
}
impl Key for u128 {
    const MAX: Self = u128::MAX;
    fn pair(low: u64, high: u64) -> Self {
        low as u128 | ((high as u128) << 64)
    }
}

#[repr(align(64))]
#[derive(Clone, Copy)]
struct Node<K>([K; 8]);

struct Index<K>(Vec<Vec<Node<K>>>);

impl<K: Key> Index<K> {
    /// Break into leaves of 8 rows. Pad with a sentinel leaf-key
    /// (and more sentinels to align); hence some key >= any query.
    /// Each parent stores maxima of its children in left-to-right order.
    fn build(t: &Column) -> Option<Self> {
        let mut h: Vec<Vec<Node<K>>> = vec![];
        let mut n = t.len() / 8 + 1; // leaves
        loop {
            let blocks = n.div_ceil(8);
            let mut level = vec![Node([K::MAX; 8]); blocks];
            if let Some(children) = h.last() {
                for (i, c) in children.iter().enumerate() {
                    level[i / 8].0[i % 8] = c.0[7];
                }
            } else {
                let mut prev = K::pair(0, 0);
                for i in 0..t.len() {
                    let k = K::pair(t.word(i, 0), t.word(i, 1));
                    if k < prev {
                        return None;
                    }
                    prev = k;
                    if i % 8 == 7 {
                        level[i / 64].0[i / 8 % 8] = k;
                    }
                }
            }
            h.push(level);
            if blocks == 1 {
                break;
            }
            n = blocks;
        }
        h.reverse();
        Some(Self(h))
    }

    #[inline(never)]
    fn run(&self, t: &Column, lo: &[u64], hi: &[u64], z: &mut [u64]) {
        z.fill(0);
        // Maintain index of first node whose subtree has a key >= query.
        for level in &self.0 {
            for ((j, &a), &b) in z.iter_mut().zip(lo).zip(hi) {
                let k = K::pair(a, b);
                let mut smaller = 0u64;
                let c = &level[*j as usize];
                for &fence in &c.0[..7] {
                    smaller = smaller.wrapping_add((fence < k) as u64);
                }
                *j = (*j << 3) | smaller;
            }
        }

        // Binary search in that leaf.
        for bit in [4, 2, 1] {
            for ((j, &a), &b) in z.iter_mut().zip(lo).zip(hi) {
                if bit == 4 {
                    *j <<= 3;
                }
                let i = *j as usize | (bit - 1);
                if i < t.len() {
                    let k = K::pair(a, b);
                    let f = K::pair(t.word(i, 0), t.word(i, 1));
                    *j |= if f < k { bit as u64 } else { 0 };
                }
            }
        }
    }
}

#[test]
fn ranks() {
    let mut s = 7u64;
    let mut rng = || {
        s ^= s << 13;
        s ^= s >> 7;
        s ^= s << 17;
        s
    };
    for w in [1, 17, 63, 64, 65, 119, 127, 128] {
        let mut key = || Bv::from_fn(w, |_| rng());
        for n in [0, 7, 8, 9, 63, 64, 65, 511, 512, 513, 4096, 4999] {
            let mut keys = (0..n).map(|_| key()).collect::<Vec<_>>();
            if n >= 2 {
                keys[0] = Bv::zero(w);
                keys[1] = Bv::ones(w);
            }
            keys.sort();
            let t = Table::lit(Column::from_fn(w, n, |i| keys[i].clone()));
            let queries =
                Column::from_fn(w, n * 2 + 16, |i| if i < n { keys[i].clone() } else { key() });
            let x = Tm::var(w, 0);
            let r = Program::new(&[x], &[t.rank(x)]);
            let out = r.eval(queries.len(), &[&queries]);
            for (q, v) in queries.iter().zip(out[0].iter()) {
                assert_eq!(v.to_usize(), keys.partition_point(|k| k < &q));
            }
            t.forget();
        }
    }
}
