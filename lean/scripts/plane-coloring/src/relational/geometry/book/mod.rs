//! Tables of corners, rays, and incidences.

use super::*;
// Shared packing in SIMD.Table.packed vertical layout, little-endian.

use std::path::PathBuf;

struct Writer<'a> {
    buf: &'a mut [u8],
    at: I,
    stride: I,
}

impl Writer<'_> {
    fn put(&mut self, width: I, mut value: I) {
        for _ in 0..width {
            self.buf[self.at / 8] |= ((value & 1) as u8) << (self.at % 8);
            value >>= 1;
            self.at += self.stride;
        }
        assert_eq!(value, 0);
    }

    fn q(&mut self, ty: I, p: I) {
        self.put(12, (ty << 10) + p);
    }

    fn square(&mut self, sq: &Square) {
        self.put(4, sq.d);
        for c in sq.c {
            if let Some(c) = c {
                self.put(1, 1);
                self.put(11, c.g.0);
                for p in c.p {
                    self.q(c.t, p);
                }
            } else {
                self.put(36, 0);
            }
        }
    }

    fn orient(&mut self, r: I, g: G) {
        self.put(1, r);
        self.put(11, g.0);
    }
}

struct Pack(PathBuf);

impl Pack {
    fn new(dir: PathBuf) -> Self {
        std::fs::create_dir_all(&dir).unwrap();
        Self(dir)
    }

    fn lut(&self, label: &str, width: I, n: I, mut f: impl FnMut(&mut Writer, I)) {
        let mut buf = vec![0; 8 + (n * width).div_ceil(8)];
        buf[..4].copy_from_slice(&u32::try_from(width).unwrap().to_le_bytes());
        buf[4..8].copy_from_slice(&u32::try_from(n).unwrap().to_le_bytes());
        let mut w = Writer { buf: &mut buf[8..], at: 0, stride: n };
        for i in 0..n {
            w.at = i;
            f(&mut w, i);
            assert_eq!(w.at, i + n * width);
        }
        std::fs::write(self.0.join(label), buf).unwrap();
    }

    fn table<T>(&self, label: &str, width: I, rows: &[T], mut f: impl FnMut(&mut Writer, &T)) {
        self.lut(label, width, rows.len(), |w, i| f(w, &rows[i]))
    }
}

mod atlas;

mod correct;
mod good;

/// Stabilizer listing indexed by type and 7-bit rank. Entries [0,16)
/// suffice except type T. Padding by identity.
fn sym(p: &Pack) {
    p.lut("sym", 11, 512, |w, i| {
        w.put(11, ty(i / 128).sym.get(i % 128).unwrap_or(&ID).0);
    });
    p.lut("sym-inverse", 7, 8192, |w, i| {
        let rank = ty(i % 4).sym.iter().position(|&g| g == G(i / 4));
        w.put(7, rank.unwrap_or(0));
    });
}

pub(crate) fn generate_atlas() {
    let out = PathBuf::from(crate::os_arguments().nth(1).expect("output directory"));
    open();
    let reps = representatives();
    let base = Source::project(reps.clone()).paths();
    atlas::write(&base, &Pack::new(out.join("Atlas")));
    let incidences = Pack::new(out.join("Incidences"));
    sym(&incidences);
    correct::write(&incidences, &base);
    good::write(&incidences, &base, reps);
}
