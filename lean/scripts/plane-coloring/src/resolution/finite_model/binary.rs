//! Small binary IO routines (all little-endian).

use crate::finite_model::num::Num;
use std::{
    fs::File,
    io::{BufReader, BufWriter, Read, Write},
};

pub fn open(path: &str) -> BufReader<File> {
    BufReader::new(File::open(path).unwrap_or_else(|e| panic!("open {path}: {e}")))
}

pub fn create(path: &str) -> BufWriter<File> {
    BufWriter::new(File::create_new(path).unwrap_or_else(|e| panic!("create {path}: {e}")))
}

pub fn trace(stem: &str) -> String {
    format!("{stem}.trace")
}
pub fn meta(stem: &str) -> String {
    format!("{stem}.meta")
}

impl<R: Read> In for R {}
pub trait In: Read {
    fn expect_end(&mut self) {
        assert_eq!(self.read(&mut [0]).unwrap(), 0, "expected EOF");
    }
    fn arr<const N: usize>(&mut self) -> [u8; N] {
        let mut a = [0; N];
        self.read_exact(&mut a).unwrap();
        a
    }
    fn raw(&mut self, n: usize) -> Vec<u8> {
        let mut a = vec![0; n];
        self.read_exact(&mut a).unwrap();
        a
    }
    fn u32(&mut self) -> u32 {
        u32::from_le_bytes(self.arr())
    }
    fn i32(&mut self) -> i32 {
        i32::from_le_bytes(self.arr())
    }
    fn us(&mut self) -> usize {
        self.u32() as usize
    }

    fn varint(&mut self) -> u64 {
        let mut v = 0;
        let mut k = 0;
        loop {
            let b = self.arr::<1>()[0];
            v |= u64::from(b & 127) << k;
            if b < 128 {
                return v;
            }
            k += 7;
        }
    }

    fn num(&mut self) -> Num {
        let n = self.varint();
        Num::from_vec((0..n).map(|_| self.varint()).collect())
    }
}

impl<W: Write> Out for W {}
pub trait Out: Write {
    fn sync(&mut self) {
        self.flush().unwrap()
    }
    fn raw(&mut self, b: &[u8]) {
        self.write_all(b).unwrap()
    }
    fn u32(&mut self, v: u32) {
        self.raw(&v.to_le_bytes())
    }
    fn i32(&mut self, v: i32) {
        self.raw(&v.to_le_bytes())
    }
    fn us(&mut self, v: usize) {
        self.u32(v.try_into().unwrap())
    }

    fn varint(&mut self, mut v: u64) {
        while v >= 128 {
            self.raw(&[(v as u8) | 128]);
            v >>= 7;
        }
        self.raw(&[v as u8]);
    }

    fn num(&mut self, v: &Num) {
        self.varint(v.slice().len() as u64);
        for &x in v.slice() {
            self.varint(x);
        }
    }
}

/// Vertical bit packer.
pub struct Pack {
    n: usize,
    bytes: Vec<u8>,
}

impl Pack {
    pub fn new(n: usize, width: usize) -> Self {
        Pack { n, bytes: vec![0; (n * width).div_ceil(8)] }
    }
    pub fn put(&mut self, i: usize, offset: usize, x: u32) {
        self.put64(i, offset, x as u64);
    }
    fn put64(&mut self, i: usize, offset: usize, mut x: u64) {
        let base = offset * self.n + i;
        while x != 0 {
            let k = base + (x.trailing_zeros() as usize) * self.n;
            self.bytes[k / 8] |= 1 << (k % 8);
            x &= x - 1;
        }
    }
    pub fn finish(self, w: &mut impl Out) {
        w.us(self.n);
        w.raw(&self.bytes);
    }
}

pub fn truncate(path: &str) -> BufWriter<File> {
    BufWriter::new(File::create(path).unwrap_or_else(|e| panic!("write {path}: {e}")))
}

/// Write column chunks.
pub fn column<T, V: Into<Num>>(w: &mut impl Out, width: usize, rows: &[T], f: impl Fn(&T) -> V) {
    let mut size = 131072usize;
    while width * size > (1 << 27) {
        size /= 2;
    }
    for chunk in rows.chunks(size) {
        let mut pack = Pack::new(chunk.len(), width);
        for (i, row) in chunk.iter().enumerate() {
            let x = f(row).into();
            assert!(x.bits() <= width);
            for (j, b) in x.slice().iter().enumerate() {
                pack.put64(i, 64 * j, *b);
            }
        }
        w.raw(&pack.bytes);
    }
}
