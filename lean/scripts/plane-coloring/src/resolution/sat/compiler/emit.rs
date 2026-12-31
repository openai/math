//! Interface output, binary Plan encoding, proof blocks.

use crate::sat::compiler::{
    cost::{self, Job},
    plan::*,
    proof::*,
    witness,
};
use std::fs::{self, File};
use std::io::{BufWriter, Write};
use std::path::Path;

pub struct Options {
    pub interface: String,
    pub chunks: String,
    pub certs: String,
}

struct Words<W>(W);

impl<W: Write> Words<W> {
    fn word(&mut self, x: u32) {
        self.0.write_all(&x.to_le_bytes()).unwrap();
    }

    fn nat(&mut self, x: usize) {
        self.word(word(x));
    }

    fn list(&mut self, xs: &[usize]) {
        self.nat(xs.len());
        for &x in xs {
            self.nat(x);
        }
    }

    fn bits(&mut self, b: &Bits) {
        // The decoder reads the low limb first.
        let limbs = b.0.chunks_exact(7).rposition(|limb| limb != [0; 7]).map_or(0, |i| i + 1);
        self.nat(limbs);
        self.0.write_all(&b.0[..limbs * 7]).unwrap();
    }
}

fn mkdir(path: &str) {
    fs::create_dir_all(Path::new(path).parent().unwrap()).unwrap();
}

fn file(path: &str) -> Words<BufWriter<File>> {
    mkdir(path);
    Words(BufWriter::new(File::create(path).unwrap()))
}

fn interface(p: &Proof, plan: &Plan, opts: &Options) {
    let mut iface = file(&opts.interface);
    let mut chunks = file(&opts.chunks);
    for (links, out) in [(&plan.input, false), (&plan.output, true)] {
        chunks.nat(links.len());
        iface.nat(links.iter().map(|l| plan.size(&l.blocks)).sum());
        let mut previous = None;
        for l in links {
            chunks.nat(plan.size(&l.blocks));
            for i in plan.concat(&l.blocks) {
                let cl = p.clause(i);
                if out {
                    assert!(cl.kind == Kind::Output && previous < Some(cl.user));
                    previous = Some(cl.user);
                } else {
                    assert!(cl.kind.input());
                }
                iface.word(cl.user);
                iface.word(cl.lo);
                iface.word(cl.hi);
                iface.word((cl.kind == Kind::Goal) as u32);
                iface.nat(p.lits(i).len());
                for &l in p.lits(i) {
                    iface.word(l);
                }
            }
        }
    }
    iface.0.flush().unwrap();
    chunks.0.flush().unwrap();
}

// Field order used by the resolution decoder.

const MAGIC: u32 = 0x31544153;

fn data(p: &Proof, plan: &Plan, first: bool, ids: &[Bid]) -> Vec<u8> {
    let mut b = Words(vec![]);
    let fmt = &plan.format;
    let d = fmt.repetitions.len();
    let w = fmt.literal_bits;
    b.word(MAGIC);
    b.word(0);
    b.word(first as u32);
    if first {
        b.nat(w);
        b.list(&fmt.repetitions);
    }
    b.nat(ids.len());
    for &id in ids {
        let block = &plan.blocks[id];
        let n = block.clauses.len();
        let m = block.rows;
        b.nat(id);
        b.nat(n);
        b.nat(m);

        let mut starts = Bits::new(m);
        let mut desc = Bits::new(n * (2 * d + 1));
        let mut vals = Bits::new(m * (1 + w));
        let mut pos = 0;
        for (k, &i) in block.clauses.iter().enumerate() {
            let cl = p.clause(i);
            desc.lane(k, n, d, fmt.endpoint(cl.lo));
            desc.lane(k + d * n, n, d, fmt.endpoint(cl.hi));
            desc.set(k + 2 * d * n, cl.kind == Kind::Goal);

            starts.set(pos, true);
            let lits = p.lits(i);
            if lits.is_empty() {
                vals.set(pos, true);
                pos += 1;
            }
            for &lit in lits {
                vals.lane(m + pos, m, w, lit);
                pos += 1;
            }
        }
        assert_eq!(pos, m);
        b.bits(&starts);
        b.bits(&desc);
        b.bits(&vals);
    }
    b.0
}

fn verify(p: &Proof, plan: &Plan, jobs: &[Job<'_>]) -> Vec<u8> {
    let mut b = Words(vec![]);
    b.word(MAGIC);
    b.word(1);
    b.nat(jobs.len());
    for &job in jobs {
        match job {
            Job::Link(out, l) => {
                b.word(1);
                b.word(out as u32);
                b.nat(l.id);
                b.word(l.offset);
                b.list(&l.blocks);
            }
            Job::Step(s) => {
                b.word(0);
                b.nat(s.id);
                b.list(&s.sources);
                b.list(&s.targets);
                b.word(s.filter.is_some() as u32);
                if let Some(f) = &s.filter {
                    b.bits(f);
                }
                match s.rule {
                    Rule::Derive { cells } => {
                        b.word(0);
                        let w = witness::derive(p, plan, s, cells);
                        b.nat(w.n);
                        b.bits(&w.free);
                        b.nat(w.benes.len());
                        for c in &w.benes {
                            b.bits(c);
                        }
                        b.bits(&w.marks);
                        b.bits(&w.runs);
                        b.bits(&w.before);
                        b.bits(&w.after);
                        b.nat(w.time_width);
                        b.bits(&w.time);
                    }
                    Rule::Copy => {
                        b.word(1);
                        assert!(plan.concat(&s.targets).eq(plan.filtered(s)));
                    }
                    Rule::Taut => b.word(2),
                }
            }
        }
    }
    b.0
}

pub fn emit(p: &Proof, plan: &Plan, opts: &Options) {
    use crate::sat::compiler::schedule::partition;

    let jobs = cost::jobs(plan);
    let checks = partition(&jobs, 100_000_000_000, |&job| cost::cost(plan, job));
    let ids: Vec<_> = (0..plan.blocks.len()).collect();
    let mut chunks = partition(&ids, 180_000_000 * 8, |&id| {
        let block = &plan.blocks[id];
        block.rows * (plan.format.literal_bits + 2)
            + block.clauses.len() * (2 * plan.format.repetitions.len() + 1)
            + 2000
    });
    if chunks.is_empty() {
        chunks.push(&[]);
    }

    println!(
        r#"{{"satDataJobs":{},"satCheckJobs":{},"satInputs":{},"satOutputs":{},"satSteps":{}}}"#,
        chunks.len(),
        checks.len(),
        plan.input.len(),
        plan.output.len(),
        plan.steps.len(),
    );
    fs::create_dir_all(&opts.certs).unwrap();
    for (i, chunk) in chunks.into_iter().enumerate() {
        fs::write(format!("{}/Data{i}.bin", opts.certs), data(p, plan, i == 0, chunk)).unwrap();
    }
    for (i, chunk) in checks.into_iter().enumerate() {
        fs::write(format!("{}/Checks{i}.bin", opts.certs), verify(p, plan, chunk)).unwrap();
    }
    interface(p, plan, opts);
}

#[cfg(test)]
mod tests {
    use super::{Bits, Words};

    fn round_trip(bits: &Bits, expected_limbs: u32) {
        let mut out = Words(Vec::new());
        out.bits(bits);
        let (header, body) = out.0.split_first_chunk::<4>().unwrap();
        let limbs = u32::from_le_bytes(*header);
        assert_eq!(limbs, expected_limbs);
        assert_eq!(body.len(), 7 * limbs as usize);
        let mut decoded = body.to_vec();
        decoded.resize(bits.0.len(), 0);
        assert_eq!(decoded, bits.0);
    }

    #[test]
    fn sparse_bitsets_preserve_limb_positions() {
        for length in [0, 1, 56, 57, 112, 113] {
            round_trip(&Bits::new(length), 0);
            for i in 0..length {
                let mut bits = Bits::new(length);
                bits.set(i, true);
                round_trip(&bits, 1 + i as u32 / 56);
            }
        }
    }
}
