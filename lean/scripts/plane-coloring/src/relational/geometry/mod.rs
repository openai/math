//! Configuration frames and their unit-distance constraints.

use std::{
    array::from_fn,
    collections::{BTreeMap, HashMap},
    sync::OnceLock,
};

type I = usize;

fn vec_n<V>(n: I, mut f: impl FnMut(I) -> V) -> Vec<V> {
    let mut v = Vec::with_capacity(n);
    for i in 0..n {
        v.push(f(i));
    }
    v
}

use std::collections::HashSet as Bag;

const JOBS: I = 4;

fn par<T: Send, R: Send, V>(
    data: &mut [T],
    start: impl Fn() -> V + Sync,
    f: impl Fn(&mut V, I, &mut T) -> R + Sync,
) -> Vec<R> {
    let n = data.len();
    let mut out = vec_n(n, |_| None);
    let q = std::sync::Mutex::new(data.iter_mut().zip(&mut out).enumerate());
    std::thread::scope(|s| {
        for _ in 0..JOBS {
            s.spawn(|| {
                let mut v = start();
                loop {
                    let z = q.lock().unwrap().next();
                    if let Some((i, (x, r))) = z {
                        *r = Some(f(&mut v, i, x));
                    } else {
                        break;
                    }
                }
            });
        }
    });
    out.into_iter().map(Option::unwrap).collect()
}

fn intern<K: Ord>(dict: &mut BTreeMap<K, I>, key: K) -> I {
    let n = dict.len();
    *dict.entry(key).or_insert(n)
}

fn short(i: I) -> u16 {
    u16::try_from(i).unwrap()
}

fn small(x: I) -> u32 {
    u32::try_from(x).unwrap()
}

fn unique<T: Ord>(v: &mut Vec<T>) {
    v.sort_unstable();
    v.dedup();
}

fn index_kept(id: &mut [I]) -> Vec<I> {
    let mut v = vec![];
    for i in 0..id.len() {
        if id[i] != 0 {
            id[i] = v.len();
            v.push(i);
        }
    }
    v
}

fn flags<T>(v: &mut Vec<T>, b: &[bool]) {
    let mut x = b.iter();
    v.retain(|_| *x.next().unwrap());
}

fn select<T: Clone>(v: &[T], old: &[I]) -> Vec<T> {
    old.iter().map(|&i| v[i].clone()).collect()
}

#[derive(Clone, Copy, Default, PartialEq, Eq, Hash)]
struct Bitset<T>(T);

type Bits = Bitset<Vec<u64>>;

type Mask = Bitset<[u64; 12]>;

const B: I = 256;

type Set = Bitset<[u64; B / 64]>;

fn bits(mut x: u64) -> impl Iterator<Item = I> {
    std::iter::from_fn(move || {
        if x == 0 {
            None
        } else {
            let i = x.trailing_zeros() as I;
            x &= x - 1;
            Some(i)
        }
    })
}

impl<T: AsRef<[u64]> + AsMut<[u64]>> Bitset<T> {
    fn get(&self, i: I) -> bool {
        self.0.as_ref()[i / 64] >> (i % 64) & 1 != 0
    }
    fn add(&mut self, i: I) {
        self.0.as_mut()[i / 64] |= 1 << (i % 64);
    }
    fn del(&mut self, i: I) {
        self.0.as_mut()[i / 64] &= !(1 << (i % 64));
    }
    #[inline(always)]
    fn any(&self) -> bool {
        self.0.as_ref().iter().fold(0, |a, x| a | x) != 0
    }
    fn cut(&mut self, b: &Self) {
        for (x, y) in self.0.as_mut().iter_mut().zip(b.0.as_ref()) {
            *x &= *y;
        }
    }
    fn or(&mut self, b: &Self) {
        for (x, y) in self.0.as_mut().iter_mut().zip(b.0.as_ref()) {
            *x |= *y;
        }
    }
    fn iter(&self) -> impl Iterator<Item = I> + '_ {
        self.0.as_ref().iter().enumerate().flat_map(|(j, &x)| bits(x).map(move |i| i + 64 * j))
    }
}

impl Bits {
    fn new(n: I) -> Self {
        Self(vec![0; n.div_ceil(64)])
    }
    fn clear(&mut self) {
        self.0.fill(0);
    }
    fn filter(&mut self, mut f: impl FnMut(I) -> bool) {
        for (j, w) in self.0.iter_mut().enumerate() {
            for i in bits(*w) {
                if !f(j * 64 + i) {
                    *w ^= 1 << i;
                }
            }
        }
    }
}

impl Mask {
    fn and(mut self, b: &Mask) -> Mask {
        self.cut(b);
        self
    }
    #[inline]
    fn meets(&self, b: &Mask) -> bool {
        self.and(b).any()
    }
}

impl FromIterator<I> for Mask {
    fn from_iter<V: IntoIterator<Item = I>>(it: V) -> Mask {
        let mut m = Mask::default();
        for i in it {
            m.add(i);
        }
        m
    }
}

impl Set {
    const ZERO: Set = Self([0; B / 64]);
    const ONE: Set = Self([!0; B / 64]);
}

impl std::ops::BitAnd for Set {
    type Output = Set;
    #[inline(always)]
    fn bitand(self, b: Set) -> Set {
        Self(from_fn(|i| self.0[i] & b.0[i]))
    }
}

impl std::ops::BitOr for Set {
    type Output = Set;
    #[inline(always)]
    fn bitor(self, b: Set) -> Set {
        Self(from_fn(|i| self.0[i] | b.0[i]))
    }
}

impl std::ops::BitXor for Set {
    type Output = Set;
    #[inline(always)]
    fn bitxor(self, b: Set) -> Set {
        Self(from_fn(|i| self.0[i] ^ b.0[i]))
    }
}

mod configuration;
use configuration::*;
mod corners;
use corners::*;
mod paths;
use paths::*;
mod squares;
use squares::*;

pub(crate) mod band;
pub(crate) mod book;
