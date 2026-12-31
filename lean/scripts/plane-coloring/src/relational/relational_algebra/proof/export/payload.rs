//! Literal data payloads, deduplicated by shape & value.
//! Split across files by raw byte volume plus estimated metadata.
use super::*;
use std::hash::{BuildHasher, RandomState};

const TARGET: usize = 120_000_000;

#[derive(Default)]
pub(super) struct Payload {
    values: Vec<Value>,
    hash: RandomState,
    lookup: HashMap<(usize, usize, u64), Vec<usize>>,
    uses: HashMap<col::Data, usize>,
    before: u128,
    after: u128,
}

struct Value {
    // Re-pack on demand (rather than caching a second copy
    // of potentially-large data).
    cut: Cut,
    bytes: usize,
    uses: usize,
    plain: bool,
}

struct Cut {
    data: col::Data,
    start: usize,
    n: usize,
}

impl Cut {
    fn pack(&self) -> Vec<u64> {
        data::pack(self.data, self.start, self.n)
    }
}

impl Value {
    fn emit(&self, out: &mut Sink, cfg: &ExportConfig) {
        // If enabling compression, soften it for data likely subject
        // to repeated decoding.
        let rho = if self.plain { 0 } else { cfg.data_compress / (1 + self.uses) };
        out.nat(rho);
        out.nat(self.cut.n);
        out.payload(&self.cut.pack());
    }
}

impl Payload {
    pub fn new(partition: &partition::Partition) -> Self {
        let mut p = Self::default();
        for job in &partition.jobs {
            for (c, _) in &job.columns {
                if let col::Op::Data(d) = c.op() {
                    *p.uses.entry(d).or_insert(0) += 1;
                }
            }
        }
        p
    }

    pub fn intern(&mut self, data: col::Data, start: usize, n: usize) -> usize {
        let cut = Cut { data, start, n };
        let packed = cut.pack();
        let bytes = 8 * packed.iter().rposition(|&x| x != 0).map_or(0, |i| i + 1);
        self.before += bytes as u128;

        let plain = data.one_chunk();
        let uses = *self.uses.get(&data).unwrap_or(&0);
        let key = (n, data.w(), self.hash.hash_one(&packed));
        let ids = self.lookup.entry(key).or_default();
        for &id in &*ids {
            let v = &mut self.values[id];
            if v.cut.pack() == packed {
                v.uses += uses;
                v.plain |= plain;
                return id;
            }
        }

        self.after += bytes as u128;
        let id = self.values.len();
        ids.push(id);
        self.values.push(Value { cut, bytes, uses, plain });
        id
    }

    /// Write the data shared by the catalog and return the number of sections emitted.
    pub fn emit(self, cfg: &ExportConfig) -> std::io::Result<usize> {
        drop(self.lookup);
        drop(self.uses);
        let mut sections = 0;
        let mut end = 0;
        while end < self.values.len() {
            let start = end;
            let mut size = 0;
            while end < self.values.len() && size < TARGET {
                size += self.values[end].bytes + 1800;
                end += 1;
            }
            cfg.section("payload", sections, |out| {
                out.nat(start);
                out.nat(end);
                out.nat(cfg.backend.budget / 8);
                for value in &self.values[start..end] {
                    value.emit(out, cfg);
                }
            })?;
            sections += 1;
        }
        Ok(sections)
    }
}
