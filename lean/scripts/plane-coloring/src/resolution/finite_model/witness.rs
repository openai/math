//! Write grounding witnesses using the indexes assigned by the SAT compiler.
//!
//! Input literal order determines the offsets into the ground clause tables.
//! Group inputs by rule and direction before batching the checks.

use crate::finite_model::{
    binary::{self, In, Out, column},
    bridge::{Bridge, NONE, Reason, Registry, Rename, VERSION, idx},
    emit,
    interface::{Row, read_row},
    justify::{self, Justification},
    rekey::Meta,
    schema::{Eval, Schema, key},
};
use std::{collections::HashMap, ops::Range};

const CHUNK_COST: usize = 1_500_000;

/// Translate interface back to original variable numbering.
fn read(r: &mut impl In, inverse: &Rename) -> Vec<Row> {
    (0..r.us())
        .map(|_| {
            let mut row = read_row(r);
            for l in &mut row.lits {
                *l = inverse.lit(*l);
            }
            row
        })
        .collect()
}

/// Greedy by weight. Positive costs. Does not split individual rows.
fn split(
    name: &str,
    costs: impl Iterator<Item = usize>,
    budget: usize,
) -> (Vec<Range<usize>>, bool) {
    let mut chunks = Vec::new();
    let (mut start, mut n, mut size, mut total) = (0, 0, 0, 0);
    for cost in costs {
        if size > 0 && size + cost > budget {
            chunks.push(start..n);
            start = n;
            size = 0;
        }
        size += cost;
        total += cost;
        n += 1;
    }
    if start < n {
        chunks.push(start..n);
    }
    eprintln!("{name}: {n} rows, cost {total}, budget {budget}, chunks {}", chunks.len());
    (chunks, total <= budget / 2)
}

struct Job {
    input: Range<usize>,
    query: Range<usize>,
}

struct Data {
    s: Schema,
    b: Bridge,
    meta: Vec<Justification>, // indexed by input occurrence ID
    input: Vec<Row>,
    output: Vec<Row>,        // indexed by output ID
    lots: HashMap<u32, u32>, // actual → index
}

impl Data {
    fn info(&self, row: &Row) -> &Justification {
        &self.meta[row.id as usize]
    }

    fn reason(&self, row: &Row) -> &Reason {
        self.b.reason(self.info(row).reason)
    }

    fn group(&self, row: &Row) -> (u32, u32) {
        self.info(row).key(&self.b)
    }

    fn jobs(&self) -> Vec<Job> {
        let (n, m) = (self.input.len(), self.b.outputs.len());
        let costs = self.input.iter().map(|r| self.info(r).cost);
        let (is, i_small) = split("input", costs, CHUNK_COST);
        let costs = self
            .b
            .outputs
            .iter()
            .map(|&id| if id == NONE { 1 } else { 1 + self.output[id as usize].lits.len() });
        let (qs, q_small) = split("query", costs, CHUNK_COST);

        if i_small && q_small {
            // Also covers both empty.
            return vec![Job { input: 0..n, query: 0..m }];
        }
        let mut jobs = vec![];
        for input in is {
            jobs.push(Job { input, query: 0..0 });
        }
        for query in qs {
            jobs.push(Job { input: n..n, query });
        }
        jobs
    }

    fn write(&self, w: &mut impl Out, ev: &mut Eval, job: Job) {
        w.u32(VERSION);
        w.us(job.input.start);
        let chunks = self.input[job.input]
            .chunk_by(|a, b| self.group(a) == self.group(b))
            .collect::<Vec<_>>();
        w.us(chunks.len());
        for rows in chunks {
            self.block(w, ev, rows);
        }

        w.us(job.query.start);
        w.us(job.query.len());
        if !job.query.is_empty() {
            self.queries(w, ev, job.query);
        }
    }

    /// One input block.
    fn block(&self, w: &mut impl Out, ev: &mut Eval, rows: &[Row]) {
        let (id, direction) = self.group(&rows[0]);
        let rule = &self.s.rules[id as usize];
        let width = rule.params.width();
        w.us(rows.len());
        w.u32(id);
        w.us(width);
        column(w, width, rows, |r| self.reason(r).rule.arg.clone());
        if rule.head.is_some() {
            w.u32(u32::from(direction != 0));
            let head: Vec<_> = rows.iter().map(|r| self.info(r).head_offset).collect();
            emit::offset(w, &head);
        }

        if direction != 0 {
            let (offsets, paths): (Vec<_>, Vec<_>) = rows
                .iter()
                .map(|r| {
                    let rev = self.info(r).reverse.as_ref().unwrap();
                    (rev.offset, &rev.path)
                })
                .unzip();
            emit::offset(w, &offsets);
            emit::back(w, &rule.body, &paths);
        } else {
            let roots: Vec<_> = rows
                .iter()
                .map(|r| {
                    let reason = self.reason(r);
                    emit::Root {
                        lot: self.b.lots[reason.lot as usize],
                        arg: reason.rule.arg.clone(),
                        offsets: justify::offsets(&self.b, reason.lot, r),
                    }
                })
                .collect();
            emit::forward(w, &self.s, ev, &rule.body, &roots);
        }
    }

    /// Match each active query row to a proved clause. Expand to one
    /// record per row and clause position, arranging by leaf.
    fn queries(&self, w: &mut impl Out, ev: &mut Eval, rows: Range<usize>) {
        let n = rows.len();
        let body = &self.s.query.as_ref().unwrap().body;
        let mut matched = vec![(0, 0); n];
        let mut children = vec![];
        let mut paths = vec![];
        for (parent, i) in rows.enumerate() {
            let id = self.b.outputs[i];
            let Some((actual, ix)) = ev.query_key(&self.s, idx(i)) else {
                assert_eq!(id, NONE);
                continue;
            };
            let lot = self.lots[&actual];
            let clause = &self.output[id as usize];
            assert!(!clause.goal && clause.range.contains(key(lot, ix)));
            matched[parent] = (lot, id);

            ev.set(actual, &idx(i).into());
            let targets: Vec<_> = clause.lits.iter().map(|&l| self.b.decode(lot, l)).collect();
            paths.extend(justify::back_paths(&self.s, ev, body, &targets));
            children.extend((0..idx(targets.len())).map(|j| emit::Child { parent, pos: j.into() }));
        }

        column(w, 8, &matched, |p| p.0);
        column(w, 32, &matched, |p| p.1);

        let mut order: Vec<_> = (0..paths.len()).collect();
        order.sort_by_key(|&i| paths[i].leaf); // stable
        emit::cover(w, 32, n, &children, &order);

        let sorted: Vec<_> = order.iter().map(|&i| &paths[i]).collect();
        let groups: Vec<_> = sorted.chunk_by(|a, b| a.leaf == b.leaf).collect();
        w.us(groups.len());
        for group in groups {
            w.us(group.len());
            emit::back(w, body, group);
        }
    }
}

/// Write registry and build Data.
fn prepare(s: Schema, b: Bridge, dir: &str, interface: &str, certs: &str) -> Data {
    assert_eq!(idx(b.outputs.len()), s.query.as_ref().unwrap().n);
    let lots = b.lots.iter().enumerate().map(|(i, &x)| (x, idx(i))).collect();
    let meta = Meta::read(dir);
    let registry = Registry::new(&s, &b, &meta.used);
    registry.write(&s, &b, &format!("{certs}/registry.bin"));
    let inverse = registry.inverse();

    let mut r = binary::open(interface);
    let input = read(&mut r, &inverse);
    let output = read(&mut r, &inverse);
    r.expect_end();
    assert!(output.iter().enumerate().all(|(i, row)| row.id == idx(i)));

    let d = Data { s, b, meta: meta.inputs, input, output, lots };
    assert!(
        d.input.is_sorted_by_key(|r| d.group(r)),
        "input clauses are not grouped by rule and direction"
    );
    d
}

pub fn run(schema: &str, bridge: &str, dir: &str, interface: &str, count: &str, certs: &str) {
    let d = prepare(Schema::read(schema), Bridge::read(bridge), dir, interface, certs);
    let mut ev = d.s.eval();
    let jobs = d.jobs();
    let n = jobs.len();
    for (i, job) in jobs.into_iter().enumerate() {
        let mut w = binary::truncate(&format!("{certs}/job{i}.bin"));
        d.write(&mut w, &mut ev, job);
        w.sync();
    }
    std::fs::write(count, format!("{n}\n")).expect("write count");
}
