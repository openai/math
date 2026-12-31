//! Small values packed in Datalog argument order. Variable semantics and
//! widths are fixed by the Lean rules (schema); mismatches here are generator bugs.

use crate::relational_algebra::{Bv, Column};
use crate::sixfold::{Raw, Sy};
use std::collections::HashMap;

pub trait Pack: Copy {
    const WIDTH: usize;
    fn pack(self) -> Bv;
}

impl Pack for bool {
    const WIDTH: usize = 1;
    fn pack(self) -> Bv {
        Bv::bool(self)
    }
}

impl Pack for u64 {
    const WIDTH: usize = 64;
    fn pack(self) -> Bv {
        Bv::from_fn(64, |_| self)
    }
}

impl<A: Pack, B: Pack> Pack for (A, B) {
    const WIDTH: usize = A::WIDTH + B::WIDTH;
    fn pack(self) -> Bv {
        self.1.pack().app(&self.0.pack())
    }
}

impl<T: Pack, const N: usize> Pack for [T; N] {
    const WIDTH: usize = N * T::WIDTH;
    fn pack(self) -> Bv {
        Bv::pack(&self.map(Pack::pack))
    }
}

/// Scalar value at specified width.
#[derive(Clone, Copy)]
pub struct B<const N: usize>(pub u64);

impl<const N: usize> Pack for B<N> {
    const WIDTH: usize = N;
    fn pack(self) -> Bv {
        assert!(N <= 64 && (self.0 == 0 || 64 - self.0.leading_zeros() as usize <= N));
        Bv::from_fn(N, |_| self.0)
    }
}

macro_rules! code {
    ($type:ident, $width:literal) => {
        impl Pack for $type {
            const WIDTH: usize = $width;
            fn pack(self) -> Bv {
                B::<$width>(self.0 as u64).pack()
            }
        }
    };
}

code!(Raw, 36);
code!(Sy, 15);

macro_rules! id {
    ($name:ident, $width:literal) => {
        #[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub struct $name(pub u32);
        code!($name, $width);
    };
}

id!(S, 19);
id!(K, 13);
id!(G, 12);
id!(U, 17);
id!(F, 15);

pub type Side = (S, S);
pub type Tie = (Side, Side);

pub fn column<T: Pack>(values: impl IntoIterator<Item = T>) -> Column {
    let mut out = Column::new(T::WIDTH);
    for value in values {
        out.push(&value.pack());
    }
    out
}

/// Append a Datalog derivation step named as in Registry.lean.
/// It is the caller's job to have already derived all premises.
/// Repeated derivations allowed.
macro_rules! step {
    ($p:expr, $rule:ident $(, $arg:expr)* $(,)?) => {
        $p.step(stringify!($rule), &[$($crate::sixfold::Pack::pack($arg)),*])
    };
}

/// The schema will be instantiated only once the dictionaries of
/// encountered values are complete. Buffer the steps until then.
#[derive(Default)]
pub struct Tape {
    rules: HashMap<&'static str, usize>,
    info: Vec<(&'static str, Vec<usize>)>,
    data: Vec<u64>,
}

impl Tape {
    pub fn push(&mut self, rule: &'static str, args: &[Bv]) {
        let i = *self.rules.entry(rule).or_insert_with(|| {
            self.info.push((rule, args.iter().map(Bv::w).collect()));
            self.info.len() - 1
        });
        assert!(self.info[i].1.iter().copied().eq(args.iter().map(Bv::w)), "{rule}");
        self.data.push(i as u64);
        self.data.extend_from_slice(Bv::pack(args).words());
    }

    pub fn replay(self, log: &mut crate::relational_rules::dlog::Log) {
        let rules: Vec<_> = self
            .info
            .iter()
            .map(|(name, widths)| {
                assert_eq!(log.instance().forwards[*name].widths, *widths, "{name}");
                (*name, widths.iter().sum::<usize>())
            })
            .collect();

        let mut data = &self.data[..];
        while let Some((&i, rest)) = data.split_first() {
            let (name, width) = rules[i as usize];
            log.push(name, Bv::from_fn(width, |j| rest[j]));
            data = &rest[width.div_ceil(64)..];
        }
    }
}
