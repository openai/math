//! Sort rows and record the permutations used to reorder them.

use super::Column;
use std::cmp::Ordering;

impl Column {
    /// Compare two rows as unsigned bit-vectors.
    #[inline]
    pub fn cmp_at(&self, i: usize, j: usize) -> Ordering {
        assert!(i < self.len() && j < self.len());
        for w in (0..self.w().div_ceil(64)).rev() {
            let cmp = self.word(i, w).cmp(&self.word(j, w));
            if cmp != Ordering::Equal {
                return cmp;
            }
        }
        Ordering::Equal
    }

    /// Gather a new column.
    pub fn select(&self, ids: &[usize]) -> Self {
        let mut out = Column::with_capacity(self.w(), ids.len());
        if self.w() != 0 && self.w() <= 64 {
            for &i in ids {
                assert!(i < self.len());
                out.push_words(&[self.word(i, 0)]);
            }
        } else if !ids.is_empty() {
            let mut tmp = vec![0; self.w().div_ceil(64)];
            for &i in ids {
                assert!(i < self.len());
                for (j, w) in tmp.iter_mut().enumerate() {
                    *w = self.word(i, j);
                }
                out.push_words(&tmp);
            }
        }
        out
    }

    /// Stable sort of row indices, by the column as unsigned key.
    /// Temporary memory ≈32 bytes per row.
    pub fn sort(&self, ids: &mut [usize]) {
        assert!(ids.iter().all(|&i| i < self.len()));
        let limbs = self.w().div_ceil(64);
        let n = ids.len();
        if limbs == 0 || n < 2 {
            return;
        }
        if n < 100 {
            ids.sort_by(|&i, &j| self.cmp_at(i, j));
            return;
        }
        if ids.windows(2).all(|p| self.cmp_at(p[0], p[1]) != Ordering::Greater) {
            return;
        }
        let mut pairs: Vec<Pair> = ids.iter().map(|&i| Pair { i, k: 0 }).collect();
        let mut tmp = vec![Pair::default(); n];
        self.sort_pairs(&mut pairs, &mut tmp, limbs);
        for (j, p) in ids.iter_mut().zip(pairs) {
            *j = p.i;
        }
    }

    /// Stable sort of identity permutation.
    pub fn argsort(&self) -> Vec<usize> {
        let mut ids: Vec<_> = (0..self.len()).collect();
        self.sort(&mut ids);
        ids
    }

    fn sort_pairs(&self, mut a: &mut [Pair], tmp: &mut [Pair], mut limbs: usize) {
        loop {
            limbs -= 1;
            for p in &mut *a {
                p.k = self.word(p.i, limbs);
            }
            by_word(a, tmp, false);
            if limbs == 0 {
                return;
            }

            // Recurse on ties; tail-recurse on any majority to limit stack depth.
            let mut pending = None;
            let mut i = 0;
            while i < a.len() {
                let mut j = i + 1;
                while j < a.len() && a[j].k == a[i].k {
                    j += 1;
                }
                if j - i >= 2 {
                    if j - i > a.len() / 2 {
                        pending = Some(i..j);
                    } else {
                        self.sort_pairs(&mut a[i..j], tmp, limbs);
                    }
                }
                i = j;
            }
            let Some(range) = pending else {
                return;
            };
            a = &mut a[range];
        }
    }
}

#[derive(Clone, Copy, Default)]
struct Pair {
    k: u64,
    i: usize,
}

// MSD radix by current limb k; output in a or tmp.
fn by_word(a: &mut [Pair], tmp: &mut [Pair], swap: bool) {
    const B: usize = 7;
    let n = a.len();
    if n < 96 {
        a.sort_by_key(|p| p.k);
        if swap {
            tmp[..n].copy_from_slice(a);
        }
        return;
    }
    let k = a[0].k;
    let mut mask = 0;
    for p in a.iter() {
        mask |= k ^ p.k;
    }
    if mask == 0 {
        if swap {
            tmp[..n].copy_from_slice(a);
        }
        return;
    }
    let shift = (64 - mask.leading_zeros() as usize).saturating_sub(B);
    let digit = |p: Pair| (p.k >> shift) as usize & ((1 << B) - 1);

    let mut ends = [0usize; 1 << B];
    for p in a.iter() {
        ends[digit(*p)] += 1;
    }
    let mut sum = 0;
    for v in &mut ends {
        let len = *v;
        *v = sum;
        sum += len;
    }
    for &p in a.iter() {
        let j = &mut ends[digit(p)];
        tmp[*j] = p;
        *j += 1;
    }
    if shift == 0 {
        if !swap {
            a.copy_from_slice(&tmp[..n]);
        }
        return;
    }
    let mut i = 0;
    for &j in &ends {
        if j > i {
            by_word(&mut tmp[i..j], &mut a[i..j], !swap);
            i = j;
        }
    }
}
