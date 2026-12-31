use super::*;
use std::cmp::Ordering;

#[inline]
pub(super) fn lo(w: usize) -> u64 {
    if w >= 64 { u64::MAX } else { (1 << w) - 1 }
}

#[derive(Clone, Hash, Eq, PartialEq)]
enum Repr {
    Tiny(u64),
    Large(Rc<[u64]>), // little endian
}

/// Fixed-width bit vector. Order by width then unsigned value.
#[derive(Clone, Hash, Eq, PartialEq)]
pub struct Bv {
    w: usize,
    data: Repr,
}
impl Ord for Bv {
    fn cmp(&self, y: &Self) -> Ordering {
        self.w.cmp(&y.w).then_with(|| self.words().iter().rev().cmp(y.words().iter().rev()))
    }
}
impl PartialOrd for Bv {
    fn partial_cmp(&self, y: &Self) -> Option<Ordering> {
        Some(self.cmp(y))
    }
}

impl fmt::Debug for Bv {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}'", self.w)?;
        let mut it = self.words().iter().rev();
        write!(f, "{:x}", it.next().unwrap_or(&0))?;
        for x in it {
            write!(f, "{:016x}", x)?;
        }
        Ok(())
    }
}

impl Bv {
    pub fn from_fn(w: usize, mut f: impl FnMut(usize) -> u64) -> Self {
        let data = if w == 0 {
            Repr::Tiny(0)
        } else if w <= 64 {
            Repr::Tiny(f(0) & lo(w))
        } else {
            Repr::Large((0..w.div_ceil(64)).map(|i| f(i) & lo(w - 64 * i)).collect())
        };
        Self { w, data }
    }
    /// Truncates.
    pub fn new(w: usize, k: usize) -> Self {
        Self::from_fn(w, |i| if i == 0 { k as u64 } else { 0 })
    }
    pub fn zero(w: usize) -> Self {
        Self::new(w, 0)
    }
    pub fn ones(w: usize) -> Self {
        Self::from_fn(w, |_| u64::MAX)
    }
    pub fn bool(b: bool) -> Self {
        Self::new(1, b as usize)
    }
    pub fn w(&self) -> usize {
        self.w
    }
    pub fn words(&self) -> &[u64] {
        match &self.data {
            Repr::Tiny(_) if self.w == 0 => &[],
            Repr::Tiny(x) => std::slice::from_ref(x),
            Repr::Large(xs) => xs,
        }
    }
    pub fn word(&self, i: usize) -> u64 {
        *self.words().get(i).unwrap_or(&0)
    }
    pub fn is_zero(&self) -> bool {
        self.words().iter().all(|x| *x == 0)
    }
    pub fn as_usize(&self) -> Option<usize> {
        usize::try_from(self.word(0)).ok().filter(|_| self.words().iter().skip(1).all(|x| *x == 0))
    }
    pub fn to_usize(&self) -> usize {
        self.as_usize().unwrap()
    }
    pub fn to_bool(&self) -> bool {
        assert_eq!(self.w, 1);
        !self.is_zero()
    }
    pub fn field(&self, start: usize) -> u64 {
        field(self.words(), start)
    }

    pub fn app(&self, lo: &Self) -> Self {
        Self::from_fn(self.w + lo.w, |i| {
            if i * 64 >= lo.w {
                self.field(i * 64 - lo.w)
            } else {
                let k = lo.w - i * 64;
                lo.word(i) | if k < 64 { self.word(0) << k } else { 0 }
            }
        })
    }
    pub fn extract(&self, start: usize, w: usize) -> Self {
        Self::from_fn(w, |i| self.field(start.saturating_add(i * 64)))
    }
    pub fn resize(&self, w: usize) -> Self {
        self.extract(0, w)
    }
    /// First is low.
    pub fn pack(xs: &[Self]) -> Self {
        match xs {
            [] => Self::zero(0),
            [x] => x.clone(),
            _ => {
                let (l, h) = xs.split_at(xs.len() / 2);
                Self::pack(h).app(&Self::pack(l))
            }
        }
    }
}

#[inline]
fn field(xs: &[u64], start: usize) -> u64 {
    let (i, r) = (start / 64, start % 64);
    let l = xs.get(i).unwrap_or(&0) >> r;
    if r == 0 { l } else { l | (xs.get(i + 1).unwrap_or(&0) << (64 - r)) }
}

/// Densely packed fixed-width column of bit vectors, row-major.
#[derive(Clone, Hash, Eq, PartialEq)]
pub struct Column {
    w: usize,
    len: usize,
    data: Vec<u64>,
}

impl fmt::Debug for Column {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Column").field("w", &self.w).field("len", &self.len).finish_non_exhaustive()
    }
}
impl Column {
    pub fn new(w: usize) -> Self {
        Self::with_capacity(w, 0)
    }
    pub fn with_capacity(w: usize, n: usize) -> Self {
        Self { w, len: 0, data: Vec::with_capacity((w * n).div_ceil(64)) }
    }
    pub fn from_fn(w: usize, n: usize, mut f: impl FnMut(usize) -> Bv) -> Self {
        let mut x = Self::with_capacity(w, n);
        for i in 0..n {
            x.push(&f(i));
        }
        x
    }
    pub fn w(&self) -> usize {
        self.w
    }
    pub fn len(&self) -> usize {
        self.len
    }
    pub fn push(&mut self, x: &Bv) {
        assert_eq!(self.w, x.w);
        self.push_words(x.words());
    }
    pub(super) fn push_words(&mut self, words: &[u64]) {
        let start = self.len * self.w;
        self.len += 1;
        self.data.resize((start + self.w).div_ceil(64), 0);
        let off = start % 64;
        for (j, &v) in words.iter().enumerate() {
            let i = start / 64 + j;
            self.data[i] |= v << off;
            if off > 0 && i + 1 < self.data.len() {
                self.data[i + 1] = v >> (64 - off);
            }
        }
    }
    pub fn get(&self, i: usize) -> Bv {
        assert!(i < self.len);
        Bv::from_fn(self.w, |j| field(&self.data, self.w * i + j * 64))
    }
    pub fn iter(&self) -> impl ExactSizeIterator<Item = Bv> + '_ {
        (0..self.len).map(|i| self.get(i))
    }
    pub fn words(&self) -> &[u64] {
        &self.data
    }
    /// Limb or zero when index out of bounds.
    #[inline]
    pub fn word(&self, i: usize, limb: usize) -> u64 {
        if i < self.len && limb < self.w.div_ceil(64) {
            field(&self.data, self.w * i + limb * 64) & lo(self.w - 64 * limb)
        } else {
            0
        }
    }
}

impl Bv {
    pub fn not(&self) -> Self {
        Self::from_fn(self.w, |i| !self.word(i))
    }
    pub fn and(&self, y: &Self) -> Self {
        self.zip(y, |x, y| x & y)
    }
    pub fn or(&self, y: &Self) -> Self {
        self.zip(y, |x, y| x | y)
    }
    pub fn xor(&self, y: &Self) -> Self {
        self.zip(y, |x, y| x ^ y)
    }
    fn zip(&self, y: &Self, f: impl Fn(u64, u64) -> u64) -> Self {
        assert_eq!(self.w, y.w);
        Self::from_fn(self.w, |i| f(self.word(i), y.word(i)))
    }

    pub fn add(&self, y: &Self) -> Self {
        assert_eq!(self.w, y.w);
        let mut c = false;
        Self::from_fn(self.w, |i| {
            let (r, b) = self.word(i).carrying_add(y.word(i), c);
            c = b;
            r
        })
    }
    pub fn sub(&self, y: &Self) -> Self {
        assert_eq!(self.w, y.w);
        let mut c = false;
        Self::from_fn(self.w, |i| {
            let (r, b) = self.word(i).borrowing_sub(y.word(i), c);
            c = b;
            r
        })
    }
    pub fn mul(&self, y: &Self) -> Self {
        assert_eq!(self.w, y.w);
        if self.w <= 64 {
            return self.zip(y, u64::wrapping_mul);
        }
        let n = self.words().len();
        let mut z = vec![0u64; n];
        for (i, &a) in self.words().iter().enumerate() {
            let mut c = 0u128;
            for (v, &b) in z[i..].iter_mut().zip(y.words()) {
                let p = a as u128 * b as u128 + *v as u128 + c;
                *v = p as u64;
                c = p >> 64;
            }
        }
        Self::from_fn(self.w, |i| z[i])
    }

    pub fn shl(&self, n: usize) -> Self {
        Self::from_fn(self.w, |i| {
            if 64 * i >= n {
                self.field(64 * i - n)
            } else {
                let d = n - 64 * i;
                if d >= 64 { 0 } else { self.word(0) << d }
            }
        })
    }
    pub fn lshr(&self, n: usize) -> Self {
        self.extract(n, self.w)
    }

    pub fn bit(&self, i: usize) -> bool {
        self.word(i / 64) >> (i % 64) & 1 != 0
    }

    pub fn div_mod(&self, y: &Self) -> (Self, Self) {
        assert_eq!(self.w, y.w);
        if y.is_zero() || self < y {
            return (Self::zero(self.w), self.clone());
        }
        if self.w <= 64 {
            return (self.zip(y, |x, y| x / y), self.zip(y, |x, y| x % y));
        }
        let mut q = vec![0; self.words().len()];
        let mut r = Self::zero(self.w);
        for i in (0..self.w).rev() {
            r = r.shl(1);
            if self.bit(i) {
                r = r.or(&Self::new(self.w, 1));
            }
            if &r >= y {
                q[i / 64] |= 1 << (i % 64);
                r = r.sub(y);
            }
        }
        (Self::from_fn(self.w, |i| q[i]), r)
    }
}

impl Column {
    /// Inverse of `words`.
    pub fn from_words(w: usize, len: usize, data: Vec<u64>) -> Self {
        let bits = w.checked_mul(len).unwrap();
        assert_eq!(data.len(), bits.div_ceil(64));
        if bits % 64 != 0 {
            assert_eq!(*data.last().unwrap() & !lo(bits % 64), 0);
        }
        Self { w, len, data }
    }

    pub fn slice(&self, start: usize, len: usize) -> Self {
        assert!(start.checked_add(len).unwrap() <= self.len);
        let w = self.w;
        let mut data: Vec<_> =
            (0..(w * len).div_ceil(64)).map(|i| field(&self.data, start * w + i * 64)).collect();
        if w * len % 64 != 0 {
            *data.last_mut().unwrap() &= lo(w * len % 64);
        }
        Self { w, len, data }
    }

    pub fn append(&mut self, other: &Self) {
        assert_eq!(self.w, other.w);
        let off = self.len * self.w % 64;
        self.len += other.len;
        if off == 0 {
            self.data.extend_from_slice(&other.data);
        } else if let Some((&word, rest)) = other.data.split_first() {
            *self.data.last_mut().unwrap() |= word << off;
            let mut carry = word >> (64 - off);
            self.data.reserve(rest.len());
            for &next in rest {
                self.data.push(carry | (next << off));
                carry = next >> (64 - off);
            }
            if self.data.len() < (self.len * self.w).div_ceil(64) {
                self.data.push(carry);
            }
        }
    }
}
