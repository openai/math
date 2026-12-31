//! Join solver sessions to query family. Two outputs:
//! * per-trace maps (variable renaming, key ranges, IO selection) for SAT
//!   proof optimization;
//! * bridge metadata for later generating grounding certificates.
//! Favor short cores in matching, both for reuse and to reduce the cost of
//! proving many inclusions of literals into query bodies.

use crate::finite_model::{
    binary::{self, Out},
    index::{Entry, Id, Index},
    metadata,
    schema::{Interval, Schema, key, keyed},
};
use std::{collections::HashMap, fs};

const NONE: u32 = u32::MAX;

fn code(i: usize) -> u32 {
    let v = u32::try_from(i).unwrap();
    assert!(v != NONE);
    v
}

/// Intern metadata in first-seen order.
struct IDs<T> {
    map: HashMap<T, u32>,
}

impl<T: Eq + std::hash::Hash> IDs<T> {
    fn new() -> Self {
        IDs { map: HashMap::new() }
    }
    fn id(&mut self, x: T) -> u32 {
        let next = self.map.len();
        *self.map.entry(x).or_insert_with(|| code(next))
    }
    fn find(&self, x: &T) -> Option<u32> {
        self.map.get(x).copied()
    }
    fn len(&self) -> usize {
        self.map.len()
    }
    fn values(self) -> impl Iterator<Item = T> {
        let mut v: Vec<_> = (0..self.len()).map(|_| None).collect();
        for (x, i) in self.map {
            v[i as usize] = Some(x);
        }
        v.into_iter().map(Option::unwrap)
    }
}

type Lots = IDs<u32>;

fn query_lots(s: &Schema) -> Lots {
    let n = s.query.as_ref().expect("schema with Query").n;
    let mut lots = Lots::new();
    let mut ev = s.eval();
    for row in 0..n {
        if let Some((lot, _)) = ev.query_key(s, row) {
            assert!(lots.id(lot) < 256, "too many lots");
        }
    }
    lots
}

struct Requests {
    /// trace (session,index) to output id + requested key range
    ids: HashMap<Id, (u32, Interval)>,
    /// query row to output id, NONE for filtered
    rows: Vec<u32>,
}

fn choose(s: &Schema, stems: &[String], lots: &Lots) -> Requests {
    // Temporary atom numbering for building the subsumption index.
    let mut vars = IDs::new();
    let mut entries = vec![];
    for (i, stem) in stems.iter().enumerate() {
        let m = metadata::read(stem);
        let Some(lot) = lots.find(&m.lot) else { continue };
        let mut pos = vec![NONE; m.num_vars];
        let mut cache = vec![NONE; m.num_vars];
        for (k, (v, _, _)) in m.vars.iter().enumerate() {
            pos[*v as usize] = code(k);
        }
        for (j, result) in m.outputs.into_iter().enumerate() {
            let Some(core) = result else { continue };
            if core.range.empty() {
                continue;
            }
            let mut lits = core.lits;
            for l in &mut lits {
                let v = (*l / 2) as usize;
                if cache[v] == NONE {
                    let a = m.vars[pos[v] as usize].1.clone();
                    cache[v] = 2 * vars.id((lot, a));
                }
                *l = cache[v] | (*l & 1);
            }
            entries.push(Entry { lits, range: keyed(lot, core.range), id: (code(i), code(j)) });
        }
    }

    eprintln!("indexing {} cores, {} output atoms", entries.len(), vars.len());
    let index = Index::new(entries, 2 * vars.len());

    let q = s.query.as_ref().unwrap();
    eprintln!("matching {} rows", q.n);
    let mut req = Requests { ids: HashMap::new(), rows: vec![NONE; q.n as usize] };
    let mut ev = s.eval();
    let (mut args, mut lits) = (vec![], vec![]);
    let (mut needed, mut width) = (0u32, 0u64);

    for row in 0..q.n {
        let Some((lot_actual, ix)) = ev.query_key(s, row) else { continue };
        let lot = lots.find(&lot_actual).unwrap();
        let k = key(lot, ix);
        lits.clear();
        ev.set(lot_actual, &row.into());
        ev.body(s, &q.body, &mut args);
        for (a, neg) in args.drain(..) {
            if let Some(v) = vars.find(&(lot, a)) {
                lits.push(2 * v + u32::from(neg));
            }
        }
        let Some((len, core_id)) = index.find(k, &mut lits) else {
            panic!("no match for query row {row} (lot {lot_actual}, ix {ix})");
        };
        let next = req.ids.len();
        let (id, r) =
            req.ids.entry(core_id).or_insert_with(|| (code(next), Interval { lo: k, hi: k }));
        r.lo = r.lo.min(k);
        r.hi = r.hi.max(k);
        req.rows[row as usize] = *id;
        needed += 1;
        width += len as u64;
    }
    eprintln!(
        "covered {} active rows with {} outputs (row core lits {})",
        needed,
        req.ids.len(),
        width
    );
    req
}

/// Assign SAT literal numbers and input provenance ids.
fn map_files(s: &Schema, stems: &[String], outdir: &str) {
    let lots = query_lots(s);
    let req = choose(s, stems, &lots);

    fs::create_dir(outdir).expect("create output directory");
    let mut list = binary::create(&format!("{outdir}/list"));
    let mut used = vec![false; stems.len()];
    for &(i, _) in req.ids.keys() {
        used[i as usize] = true;
    }

    let mut vars = IDs::new();
    let mut inputs = IDs::new();

    for (i, stem) in stems.iter().enumerate() {
        if !used[i] {
            continue;
        }
        let m = metadata::read(stem);
        let lot = lots.find(&m.lot).unwrap();
        let path = format!("{outdir}/{i}.map");
        list.raw(format!("{} {}\n", binary::trace(stem), path).as_bytes());
        let mut w = binary::create(&path);

        // Trace variables to positive SAT literals. Unused variables may
        // get arbitrary global mappings.
        let mut assignment = vec![0; m.num_vars];
        for (v, a, g) in m.vars {
            let id = vars.id((lot, a, g));
            assert!(id < (NONE >> 2));
            assignment[v as usize] = 4 * id + if g { 0 } else { 2 };
        }
        w.us(assignment.len());
        for l in assignment {
            w.u32(l);
        }

        // Input clauses, goals.
        w.us(m.inputs.len());
        for (v, why) in m.inputs {
            w.u32(v);
            record(&mut w, inputs.id((lot, why.rule)), keyed(lot, why.range));
        }
        w.us(m.goals.len());
        for why in m.goals {
            record(&mut w, inputs.id((lot, why.rule)), keyed(lot, why.range));
        }

        // Output requests.
        w.us(m.outputs.len());
        for j in 0..m.outputs.len() {
            let (id, r) = req
                .ids
                .get(&(i as u32, j as u32))
                .copied()
                .unwrap_or((NONE, Interval { lo: 0, hi: 0 }));
            record(&mut w, id, r);
        }
        w.sync();
    }
    list.sync();

    // Additional metadata for linking to the SAT interface.
    eprintln!(
        "used {} traces; {} lots, {} SAT variables, {} input reasons",
        used.iter().filter(|&&b| b).count(),
        lots.len(),
        vars.len(),
        inputs.len()
    );
    let mut w = binary::create(&format!("{outdir}/bridge"));
    w.us(lots.len());
    for a in lots.values() {
        w.u32(a);
    }
    w.us(vars.len());
    for (lot, a, g) in vars.values() {
        w.raw(&[lot as u8, g as u8]);
        metadata::app(&mut w, &a);
    }
    w.us(inputs.len());
    for (lot, a) in inputs.values() {
        w.raw(&[lot as u8]);
        metadata::app(&mut w, &a);
    }
    w.us(req.rows.len());
    for id in req.rows {
        w.u32(id);
    }
    w.sync();
}

fn record(w: &mut impl Out, id: u32, r: Interval) {
    w.u32(id);
    w.u32(r.lo);
    w.u32(r.hi);
}

pub fn run(schema: &str, stems: &str, outdir: &str) {
    assert!(!outdir.contains(char::is_whitespace));
    let stems: Vec<_> = fs::read_to_string(stems)
        .expect("read stems")
        .split_whitespace()
        .map(String::from)
        .collect();
    map_files(&Schema::read(schema), &stems, outdir);
}
