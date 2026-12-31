//! Reuse clauses across stamps: learn a deterministic library for
//! *all* solver losses jointly. In the final certificate keep just
//! the clauses for demanded jobs. A static clause is cited at its
//! own (possibly earlier) rank; dynamic exclusions always proved
//! at each job’s original predecessor rank.

use super::*;
use std::io::{Read, Write};

// Keep the clause library for the two passes of one band certificate.

impl Dump for IR {
    fn dump(&self, w: &mut impl Write) {
        self.clauses.len().dump(w);
        for c in &self.clauses {
            (c.sp, c.y, c.rank).dump(w);
            c.phi.dump(w);
            for ls in [&c.outlets, &c.blockers] {
                ls.len().dump(w);
                for &(x, d) in ls {
                    small(x * 16 + d).dump(w);
                }
            }
        }
        self.jobs.len().dump(w);
        for j in &self.jobs {
            (j.k.pack(), j.c, j.rank).dump(w);
        }
    }

    fn undump(r: &mut impl Read) -> Self {
        let clauses = (0..I::undump(r))
            .map(|_| {
                let (sp, y, rank) = Dump::undump(r);
                let phi = Dump::undump(r);
                let mut labels = || {
                    (0..I::undump(r))
                        .map(|_| {
                            let z = u32::undump(r) as I;
                            (z / 16, z % 16)
                        })
                        .collect()
                };
                Clause { sp, y, rank, phi, outlets: labels(), blockers: labels() }
            })
            .collect();
        let jobs = (0..I::undump(r))
            .map(|_| {
                let (code, c, rank) = Dump::undump(r);
                Job { k: L::unpack(code), c, rank }
            })
            .collect();
        IR { clauses, jobs }
    }
}

impl IR {
    pub(super) fn master(f: &EdgeData) -> Self {
        let path = std::path::PathBuf::from("supports/master.bin");

        if path.try_exists().unwrap() {
            eprintln!("reading {path:?} (caller responsible for freshness)");
            return Dump::read_dump(path);
        }
        let ir = learn::all(f);
        let staging = path.with_extension("tmp");
        let mut w = std::io::BufWriter::new(std::fs::File::create_new(&staging).unwrap());
        ir.dump(&mut w);
        w.flush().unwrap();
        std::fs::rename(&staging, &path).unwrap();
        ir
    }

    pub(super) fn subset(&self, tokens: &[usize]) -> Self {
        let mut jobs = select(&self.jobs, tokens);
        let mut used = jobs.iter().map(|j| j.c).collect();
        unique(&mut used);
        let index: HashMap<_, _> = used.iter().enumerate().map(|(j, &c)| (c, j)).collect();
        for job in &mut jobs {
            job.c = index[&job.c];
        }
        IR { clauses: select(&self.clauses, &used), jobs }
    }
}
