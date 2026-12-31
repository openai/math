//! Unsigned finite bit strings for evaluating schemas.
//!
//! Canonical representation (so structural equality is semantic equality).
//! Width external. Optimize the common case fitting in 64 bits.

use std::{cmp::Ordering, rc::Rc};

#[derive(Clone, Eq, PartialEq, Hash, Debug)]
pub enum Num {
    Small(u64),
    Wide(Rc<Vec<u64>>),
}

use Num::*;

impl Default for Num {
    fn default() -> Self {
        Num::ZERO
    }
}

pub fn words(w: usize) -> usize {
    w.div_ceil(64)
}

fn mask(w: usize) -> u64 {
    if w >= 64 { u64::MAX } else { (1 << w) - 1 }
}

impl Num {
    pub const ZERO: Self = Small(0);
    pub const ONE: Self = Small(1);

    pub fn from_vec(mut v: Vec<u64>) -> Self {
        while v.last() == Some(&0) {
            v.pop();
        }
        if v.len() < 2 { Small(v.first().copied().unwrap_or(0)) } else { Wide(Rc::new(v)) }
    }

    #[inline]
    pub fn word(&self, i: usize) -> u64 {
        match self {
            Small(v) => {
                if i == 0 {
                    *v
                } else {
                    0
                }
            }
            Wide(v) => v.get(i).copied().unwrap_or(0),
        }
    }

    pub fn slice(&self) -> &[u64] {
        match self {
            Small(0) => &[],
            Small(v) => std::slice::from_ref(v),
            Wide(v) => v,
        }
    }

    #[inline]
    pub fn low(&self) -> u64 {
        self.word(0)
    }

    pub fn as_u32(&self) -> u32 {
        let Small(v) = self else { panic!("number too big") };
        u32::try_from(*v).unwrap()
    }

    pub fn saturate(&self) -> usize {
        match self {
            Small(v) => usize::try_from(*v).unwrap_or(usize::MAX),
            Wide(_) => usize::MAX,
        }
    }

    pub fn bits(&self) -> usize {
        let v = self.slice();
        let Some(x) = v.last() else { return 0 };
        64 * v.len() - x.leading_zeros() as usize
    }

    pub fn bool(&self) -> bool {
        self.low() != 0 // on 1-bit values
    }

    pub fn bit(&self, i: usize) -> u64 {
        (self.word(i / 64) >> (i % 64)) & 1
    }

    fn shifted(&self, i: usize) -> u64 {
        let x = self.word(i / 64);
        let r = i % 64;
        if r == 0 { x } else { (x >> r) | (self.word(i / 64 + 1) << (64 - r)) }
    }

    pub fn build(mut word: impl FnMut(usize) -> u64, w: usize) -> Self {
        if w <= 64 {
            return if w == 0 { Self::ZERO } else { Small(word(0) & mask(w)) };
        }
        let mut v: Vec<_> = (0..words(w)).map(word).collect();
        if w % 64 != 0 {
            *v.last_mut().unwrap() &= mask(w % 64);
        }
        Self::from_vec(v)
    }

    #[inline]
    pub fn extract(&self, i: usize, w: usize) -> Self {
        if let Small(v) = self {
            if i >= 64 { Self::ZERO } else { Small((v >> i) & mask(w)) }
        } else {
            Self::build(|j| self.shifted(i.saturating_add(64 * j)), w)
        }
    }

    // Low k bits from y (usually fitting); higher bits from self.
    #[inline]
    pub fn append(&self, y: &Self, k: usize, w: usize) -> Self {
        if k >= w {
            return y.extract(0, w);
        }
        if w <= 64 {
            return Small(((self.low() << k) & mask(w)) | (y.low() & mask(k)));
        }
        self.append_wide(y, k, w)
    }

    fn append_wide(&self, y: &Self, k: usize, w: usize) -> Self {
        Self::build(
            |j| {
                let i = 64 * j;
                if i >= k {
                    self.shifted(i - k)
                } else if k - i >= 64 {
                    y.word(j)
                } else {
                    (y.word(j) & mask(k - i)) | (self.low() << (k - i))
                }
            },
            w,
        )
    }

    pub fn bitwise(&self, y: &Self, f: impl Fn(u64, u64) -> u64, w: usize) -> Self {
        Self::build(|j| f(self.word(j), y.word(j)), w)
    }

    // Width-restricted addition or subtraction.
    pub fn add(&self, y: &Self, sub: bool, w: usize) -> Self {
        let mut carry = u64::from(sub);
        let xor = if sub { u64::MAX } else { 0 };
        Self::build(
            |j| {
                let (a, c1) = self.word(j).overflowing_add(y.word(j) ^ xor);
                let (b, c2) = a.overflowing_add(carry);
                carry = u64::from(c1 || c2);
                b
            },
            w,
        )
    }

    pub fn succ(&self) -> Self {
        if let Small(v) = self {
            if let Some(w) = v.checked_add(1) {
                return Small(w);
            }
        }
        self.add(&Self::ONE, false, self.bits() + 1)
    }

    pub fn pow2(k: usize) -> Self {
        Self::ONE.append(&Self::ZERO, k, k + 1)
    }

    pub fn mul(&self, y: &Self, w: usize) -> Self {
        if w <= 64 {
            return Small(self.low().wrapping_mul(y.low()) & mask(w));
        }
        let mut v = vec![0u64; words(w)];
        for (i, &x) in self.slice().iter().enumerate().take(v.len()) {
            let mut c = 0u128;
            for (j, z) in v[i..].iter_mut().enumerate() {
                let p = u128::from(x) * u128::from(y.word(j)) + c + u128::from(*z);
                *z = p as u64;
                c = p >> 64;
            }
        }
        if w % 64 != 0 {
            *v.last_mut().unwrap() &= mask(w % 64);
        }
        Self::from_vec(v)
    }

    pub fn divmod(&self, y: &Self) -> (Self, Self) {
        if y == &Self::ZERO {
            return (Self::ZERO, self.clone());
        }
        if let (Small(a), Small(b)) = (self, y) {
            return (Small(a / b), Small(a % b));
        }
        let w = self.bits();
        let mut q = vec![0; words(w)];
        let mut r = self.clone();
        while &r >= y {
            let mut k = r.bits() - y.bits();
            let mut d = y.append(&Self::ZERO, k, w);
            if d > r {
                k -= 1;
                d = y.append(&Self::ZERO, k, w);
            }
            r = r.add(&d, true, w);
            q[k / 64] |= 1 << (k % 64);
        }
        (Self::from_vec(q), r)
    }

    pub fn hex(s: &str) -> Self {
        Self::from_vec(
            s.as_bytes()
                .rchunks(16)
                .map(|b| u64::from_str_radix(std::str::from_utf8(b).unwrap(), 16).unwrap())
                .collect(),
        )
    }
}

impl Ord for Num {
    #[inline]
    fn cmp(&self, other: &Self) -> Ordering {
        if let (Small(a), Small(b)) = (self, other) {
            return a.cmp(b);
        }
        let (x, y) = (self.slice(), other.slice());
        x.len().cmp(&y.len()).then_with(|| x.iter().rev().cmp(y.iter().rev()))
    }
}

impl PartialOrd for Num {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl From<u32> for Num {
    fn from(x: u32) -> Self {
        Small(u64::from(x))
    }
}
impl From<bool> for Num {
    fn from(x: bool) -> Self {
        Small(u64::from(x))
    }
}
