use std::fs::File;
use std::io::{self, BufWriter, Write};

/// Writer for one section. Reports any I/O error when the section is complete.
pub struct Sink {
    file: BufWriter<File>,
    status: io::Result<()>,
}

impl Sink {
    pub fn write(file: File, body: impl FnOnce(&mut Self)) -> io::Result<()> {
        let mut out = Self { file: BufWriter::with_capacity(256 * 1024, file), status: Ok(()) };
        out.raw(b"RA2:");
        body(&mut out);
        out.status?;
        out.file.flush()
    }

    fn raw(&mut self, bytes: &[u8]) {
        if self.status.is_ok() {
            self.status = self.file.write_all(bytes);
        }
    }

    pub fn nat(&mut self, mut n: usize) {
        while n >= 128 {
            self.raw(&[(n as u8) | 128]);
            n >>= 7;
        }
        self.raw(&[n as u8]);
    }
    pub fn bytes(&mut self, xs: &[u8]) {
        self.nat(xs.len());
        self.raw(xs);
    }
    pub fn string(&mut self, s: &str) {
        self.bytes(s.as_bytes());
    }
    pub fn big(&mut self, words: &[u64]) {
        // Scalar parameters can be raw Nat literals in .olean.
        assert!(words.len() <= 480 * 1024 / 64, "scalar width limit");
        self.payload(words);
    }
    pub fn payload(&mut self, words: &[u64]) {
        let n = words.iter().rposition(|&x| x != 0).map_or(0, |i| i + 1);
        self.nat(n * 8);
        for x in &words[..n] {
            self.raw(&x.to_le_bytes());
        }
    }
}
