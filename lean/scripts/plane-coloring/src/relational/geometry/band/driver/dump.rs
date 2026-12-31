//! Serialization for solver intermediates. Assumes well-formed input.

use crate::band_claims::{Demand, Log};
use crate::relational_algebra::{Bv, Column};
use std::collections::BTreeMap;
use std::fs::File;
use std::io::{BufReader, BufWriter, Read, Write};
use std::path::Path;

pub trait Dump: Sized {
    fn dump(&self, w: &mut impl Write);
    fn undump(r: &mut impl Read) -> Self;

    fn write_dump(&self, path: impl AsRef<Path>) {
        let mut w = BufWriter::with_capacity(1 << 20, File::create(path).unwrap());
        self.dump(&mut w);
        w.flush().unwrap();
    }

    fn read_dump(path: impl AsRef<Path>) -> Self {
        let mut r = BufReader::with_capacity(1 << 20, File::open(path).unwrap());
        let x = Self::undump(&mut r);
        assert_eq!(r.read(&mut [0]).unwrap(), 0);
        x
    }
}

macro_rules! nums {
    ($($t:ty),*) => {$(
        impl Dump for $t {
            fn dump(&self, w:&mut impl Write) { w.write_all(&self.to_le_bytes()).unwrap(); }
            fn undump(r:&mut impl Read) -> Self {
                let mut buf = [0; size_of::<$t>()];
                r.read_exact(&mut buf).unwrap();
                Self::from_le_bytes(buf)
            }
        }
    )*}
}

nums!(u8, u16, u32, u64, u128, usize, i8, i16, i32, i64, i128, isize, f32, f64);
impl Dump for bool {
    fn dump(&self, w: &mut impl Write) {
        (*self as u8).dump(w);
    }
    fn undump(r: &mut impl Read) -> Self {
        u8::undump(r) != 0
    }
}
impl Dump for String {
    fn dump(&self, w: &mut impl Write) {
        self.len().dump(w);
        w.write_all(self.as_bytes()).unwrap();
    }
    fn undump(r: &mut impl Read) -> Self {
        Self::from_utf8(Vec::undump(r)).unwrap()
    }
}
impl<T: Dump> Dump for Vec<T> {
    fn dump(&self, w: &mut impl Write) {
        self.len().dump(w);
        for x in self {
            x.dump(w);
        }
    }
    fn undump(r: &mut impl Read) -> Self {
        (0..usize::undump(r)).map(|_| T::undump(r)).collect()
    }
}
impl<T: Dump, const N: usize> Dump for [T; N] {
    fn dump(&self, w: &mut impl Write) {
        for x in self {
            x.dump(w);
        }
    }
    fn undump(r: &mut impl Read) -> Self {
        std::array::from_fn(|_| T::undump(r))
    }
}
impl<T: Dump> Dump for Option<T> {
    fn dump(&self, w: &mut impl Write) {
        self.is_some().dump(w);
        if let Some(x) = self {
            x.dump(w);
        }
    }
    fn undump(r: &mut impl Read) -> Self {
        bool::undump(r).then(|| T::undump(r))
    }
}
impl<K: Ord + Dump, T: Dump> Dump for BTreeMap<K, T> {
    fn dump(&self, w: &mut impl Write) {
        self.len().dump(w);
        for (k, v) in self {
            k.dump(w);
            v.dump(w);
        }
    }
    fn undump(r: &mut impl Read) -> Self {
        (0..usize::undump(r)).map(|_| Dump::undump(r)).collect()
    }
}

macro_rules! tuples {
    () => {};
    ($first:ident:$i:tt $($tt:tt)*) => {
        tuples!($($tt)*);
        tuples!(make $first:$i $($tt)*);
    };
    (make $($T:ident:$x:tt)*) => {
        impl<$($T:Dump),*> Dump for ($($T,)*) {
            fn dump(&self,w:&mut impl Write) {
                let ($($x,)*) = self; $($x.dump(w);)*
            }
            fn undump(r:&mut impl Read) -> Self { ($($T::undump(r),)*) }
        }
    };
}
tuples!(A:a B:b C:c D:d E:e F:f G:g H:h);
impl Dump for () {
    fn dump(&self, _: &mut impl Write) {}
    fn undump(_: &mut impl Read) -> Self {}
}

macro_rules! dump_impl {
    ($t:ty, $($f:tt),* $(,)?) => {
        impl Dump for $t {
            fn dump(&self,_w:&mut impl ::std::io::Write) { $(Dump::dump(&self.$f,_w);)* }
            fn undump(_r:&mut impl ::std::io::Read) -> Self { Self { $($f:Dump::undump(_r),)* } }
        }
    };
}
dump_impl!(super::Clock, next);
dump_impl!(Log, keys, ranks, payload);

impl Dump for Bv {
    fn dump(&self, w: &mut impl Write) {
        self.w().dump(w);
        for x in self.words() {
            x.dump(w);
        }
    }
    fn undump(r: &mut impl Read) -> Self {
        Bv::from_fn(usize::undump(r), |_| u64::undump(r))
    }
}
impl Dump for Column {
    fn dump(&self, w: &mut impl Write) {
        self.w().dump(w);
        self.len().dump(w);
        self.words().len().dump(w);
        for x in self.words() {
            x.dump(w);
        }
    }
    fn undump(r: &mut impl Read) -> Self {
        Column::from_words(usize::undump(r), usize::undump(r), Vec::undump(r))
    }
}
impl Dump for Demand {
    fn dump(&self, w: &mut impl Write) {
        self.entries().len().dump(w);
        for (n, s) in self.entries() {
            n.dump(w);
            s.sorted().dump(w);
        }
    }
    fn undump(r: &mut impl Read) -> Self {
        let mut d = Demand::default();
        for _ in 0..usize::undump(r) {
            let n = String::undump(r);
            let xs = Column::undump(r);
            let s = d.set_mut(&n, xs.w());
            s.load_sorted(xs);
        }
        d
    }
}
dump_impl!(crate::band_claims::BatchId, rank, priority, name);
