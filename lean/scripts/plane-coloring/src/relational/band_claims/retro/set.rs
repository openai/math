//! Sets of tokens. Loading from sorted columns for compact proof
//! generation is cheap, with no hash index needed until mutation.

use crate::relational_algebra::{Bv, Column};
use std::{cmp::Ordering, collections::HashSet, hash::Hash};

trait Key: Eq + Hash + Ord + Clone {
    fn make(x: &Bv) -> Self;
    fn unpack(&self, w: usize) -> Bv;
}
impl Key for Bv {
    fn make(x: &Bv) -> Self {
        x.clone()
    }
    fn unpack(&self, _: usize) -> Bv {
        self.clone()
    }
}
impl Key for u32 {
    fn make(x: &Bv) -> Self {
        x.word(0) as u32
    }
    fn unpack(&self, w: usize) -> Bv {
        Bv::from_fn(w, |_| *self as u64)
    }
}
impl<const N: usize> Key for [u64; N] {
    fn make(x: &Bv) -> Self {
        std::array::from_fn(|i| x.word(N - 1 - i))
    }
    fn unpack(&self, w: usize) -> Bv {
        Bv::from_fn(w, |i| self[N - 1 - i])
    }
}

fn sorted<K: Key>(s: &HashSet<K>, w: usize) -> Column {
    let mut v: Vec<_> = s.iter().cloned().collect();
    v.sort_unstable();
    Column::from_fn(w, v.len(), |i| v[i].unpack(w))
}

fn search(s: &Column, x: &Bv) -> bool {
    let (mut l, mut r) = (0, s.len());
    while l < r {
        let i = l + (r - l) / 2;
        let words = x.words().len();
        match (0..words).rev().map(|j| s.word(i, j)).cmp(x.words().iter().rev().copied()) {
            Ordering::Less => l = i + 1,
            Ordering::Equal => return true,
            Ordering::Greater => r = i,
        }
    }
    false
}

/// A set of tokens (claim indices).
#[derive(Clone)]
pub struct TokenSet {
    w: usize,
    repr: Repr,
}

macro_rules! variants {
    ($($V:ident: $K:ty = $pat:pat),+) => {
        #[derive(Clone)]
        enum Repr {
            Frozen(Column),
            $($V(HashSet<$K>),)+
        }

        impl TokenSet {
            pub fn new(w:usize) -> Self {
                Self { w, repr: match w { $($pat => Repr::$V(HashSet::new()),)+ } }
            }
            pub fn len(&self) -> usize {
                match &self.repr {
                    Repr::Frozen(s) => s.len(),
                    $(Repr::$V(s) => s.len(),)+
                }
            }
            pub fn contains(&self, x:&Bv) -> bool {
                assert_eq!(x.w(),self.w);
                match &self.repr {
                    Repr::Frozen(s) => search(s,x),
                    $(Repr::$V(s) => s.contains(&<$K>::make(x)),)+
                }
            }
            pub fn insert(&mut self, x:&Bv) -> bool {
                assert_eq!(x.w(),self.w);
                match &mut self.repr {
                    Repr::Frozen(_) => self.thaw_and_insert(x),
                    $(Repr::$V(s) => s.insert(<$K>::make(x)),)+
                }
            }
            pub fn sorted(&self) -> Column {
                match &self.repr {
                    Repr::Frozen(s) => s.clone(),
                    $(Repr::$V(s) => sorted(s,self.w),)+
                }
            }
        }
    }
}
variants!(
    Tiny: u32 = 0..=32,
    One: [u64;1] = 33..=64,
    Two: [u64;2] = 65..=128,
    Three: [u64;3] = 129..=192,
    Four: [u64;4] = 193..=256,
    Other: Bv = _
);

impl TokenSet {
    pub fn w(&self) -> usize {
        self.w
    }
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub fn load_sorted(&mut self, xs: Column) {
        assert!(self.is_empty());
        assert_eq!(self.w, xs.w());
        assert!((1..xs.len()).all(|i| xs.cmp_at(i - 1, i).is_lt()));
        self.repr = Repr::Frozen(xs);
    }

    fn thaw_and_insert(&mut self, x: &Bv) -> bool {
        let old = std::mem::replace(self, Self::new(self.w));
        let Repr::Frozen(s) = old.repr else { unreachable!() };
        for y in s.iter() {
            self.insert(&y);
        }
        self.insert(x)
    }
}

#[test]
fn freeze() {
    for w in [0, 31, 60, 80, 173, 240, 260] {
        let xs: Vec<_> = (0..40).map(|i| Bv::from_fn(w, |j| i ^ (0xf0 * j as u64))).collect();
        let mut s = TokenSet::new(w);
        for x in &xs {
            s.insert(x);
        }
        let mut t = TokenSet::new(w);
        t.load_sorted(s.sorted());
        assert!(xs.iter().all(|x| t.contains(x)));
        assert!(!t.insert(&xs[0]));
        assert_eq!(s.sorted(), t.sorted());
    }
}
