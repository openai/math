//! Before satc: rekey and arrange for grouping of input clauses.

use crate::finite_model::{
    binary::{self, In, Out},
    bridge::{Bridge, Registry, idx},
    interface::Row,
    justify::{self, Justification, Path, Reverse},
    schema::{Interval, Schema},
};

fn copy_word(r: &mut impl In, w: &mut impl Out) -> u32 {
    let x = r.u32();
    w.u32(x);
    x
}

/// Read a resolution proof after trimming and reindexing.
fn transcode(
    path: &str,
    mut w: impl Out,
    mut lit: impl FnMut(u32) -> u32,
    mut input_id: impl FnMut(Row) -> u32,
) {
    let r = &mut binary::open(path);
    let w = &mut w;
    let mut lits = vec![];
    for _ in 0..copy_word(r, w) {
        lits.clear();
        for _ in 0..copy_word(r, w) {
            let l = r.u32();
            lits.push(l);
            w.u32(lit(l));
        }
        match copy_word(r, w) {
            tag @ (0 | 1) => {
                let id = r.u32();
                let range = Interval { lo: r.u32(), hi: r.u32() };
                w.u32(input_id(Row { id, range, goal: tag == 1, lits: lits.clone() }));
                w.u32(range.lo);
                w.u32(range.hi);
            }
            2 => {} // tautology
            3 => {
                for _ in 0..copy_word(r, w) {
                    copy_word(r, w);
                    w.u32(lit(r.u32()));
                }
                copy_word(r, w);
            }
            _ => panic!("unknown proof tag"),
        }
    }
    for _ in 0..copy_word(r, w) {
        copy_word(r, w);
        copy_word(r, w);
    }
    r.expect_end();
    w.sync();
}

/// Scratch metadata for the witness step.
pub struct Meta {
    /// For reconstructing Registry.
    pub used: Vec<u8>,
    /// Indexed by occurrence ID.
    pub inputs: Vec<Justification>,
}

impl Meta {
    fn write(&self, dir: &str) {
        let mut w = binary::truncate(&format!("{dir}/meta"));
        w.us(self.used.len());
        w.raw(&self.used);
        w.us(self.inputs.len());
        for j in &self.inputs {
            w.u32(j.reason);
            w.varint(j.cost as u64);
            w.varint(j.head_offset as u64);
            w.varint(j.direction() as u64);
            if let Some(rev) = &j.reverse {
                w.varint(rev.offset as u64);
                w.varint(rev.path.indices.len() as u64);
                for x in rev.path.indices.iter() {
                    w.num(x);
                }
            }
        }
        w.sync();
    }

    pub fn read(dir: &str) -> Self {
        let mut r = binary::open(&format!("{dir}/meta"));
        let len = r.us();
        let used = r.raw(len);
        let inputs = (0..r.us())
            .map(|_| Justification {
                reason: r.u32(),
                cost: r.varint() as usize,
                head_offset: r.varint() as u32,
                reverse: match r.varint() as u32 {
                    0 => None,
                    d => Some(Reverse {
                        offset: r.varint() as u32,
                        path: Path {
                            leaf: d - 1,
                            indices: (0..r.varint()).map(|_| r.num()).collect(),
                        },
                    }),
                },
            })
            .collect();
        r.expect_end();
        Meta { used, inputs }
    }
}

fn order(s: &Schema, b: &Bridge, meta: &Meta, path: &str) {
    // One priority per (rule,direction), so satc retains some freedom.
    let mut bases = vec![];
    let mut n = 0u32;
    for r in &s.rules {
        bases.push(n);
        n += 1 + justify::leaf_count(&r.body);
    }
    let mut w = binary::truncate(path);
    for j in &meta.inputs {
        let (rule, direction) = j.key(b);
        w.u32(bases[rule as usize] + direction);
    }
    w.sync();
}

/// Input ID: occurrence in the concatenation of files, starting at 0.
/// Query IDs unchanged. Rename injectively on used variables.
pub fn run(schema: &str, bridge: &str, dir: &str, proofs: &[String]) {
    let s = Schema::read(schema);
    let b = Bridge::read(bridge);

    let mut used = vec![0; b.nvars()];
    let mut rows = vec![];
    for path in proofs {
        transcode(
            path,
            std::io::sink(),
            |l| {
                used[(l / 4) as usize] = 1;
                l
            },
            |row| {
                rows.push(row);
                0
            },
        );
    }
    eprintln!("justifying {} input occurrences", rows.len());
    b.check_used(&s, &used);
    let meta = Meta { used, inputs: justify::justify(&s, &b, &rows) };
    drop(rows);

    order(&s, &b, &meta, &format!("{dir}/order"));
    meta.write(dir);

    let ren = Registry::new(&s, &b, &meta.used).forward(b.nvars());
    let mut count = 0;
    for (i, path) in proofs.iter().enumerate() {
        transcode(
            path,
            binary::truncate(&format!("{dir}/{i}.proof")),
            |l| ren.lit(l),
            |_| {
                count += 1;
                count - 1
            },
        );
    }
    assert_eq!(count, idx(meta.inputs.len()));
}
