//! Encode resolution traces for the proof compiler.

use crate::sat::optimizer::db::*;
use std::collections::HashMap;
use std::fs::File;
use std::io::{BufReader, BufWriter, Read, Write};

struct Reader(BufReader<File>);

impl Reader {
    fn new(path: &str) -> Self {
        Reader(BufReader::new(File::open(path).unwrap()))
    }
    fn get(&mut self) -> u32 {
        let mut buf = [0; 4];
        self.0.read_exact(&mut buf).unwrap();
        u32::from_le_bytes(buf)
    }
    fn table(&mut self) -> Vec<(u32, Range)> {
        (0..self.get()).map(|_| (self.get(), Range { lo: self.get(), hi: self.get() })).collect()
    }
    fn end(mut self) {
        assert_eq!(self.0.read(&mut [0]).unwrap(), 0);
    }
}

struct Vars<'a> {
    ext: &'a mut Vec<u32>,
    index: &'a mut HashMap<u32, Lit>,
    forward: Vec<u32>,
    cache: Vec<Lit>,
}

impl Vars<'_> {
    fn map(&mut self, solver_lit: u32) -> Lit {
        let i = (solver_lit >> 1) as usize;
        let mut l = self.cache[i];
        if l == NONE {
            let x = self.forward[i];
            let p = *self.index.entry(x & !1).or_insert_with(|| {
                self.ext.push(x & !1);
                id(2 * self.ext.len()) - 2
            });
            l = p ^ (x & 1);
            self.cache[i] = l;
        }
        l ^ (solver_lit & 1)
    }
}

fn append(d: &mut Db, index: &mut HashMap<u32, Lit>, trace: &str, map: &str) {
    let mut f = Reader::new(trace);
    let mut m = Reader::new(map);
    let n = f.get();
    assert_eq!(n, m.get());
    let forward: Vec<u32> = (0..n)
        .map(|_| {
            let local = f.get() == 0;
            let l = m.get();
            assert!(local || l & 2 == 0, "mapped global variable to local literal");
            l
        })
        .collect();
    let (inputs, goals, qs) = {
        let a: Vec<_> =
            (0..m.get()).map(|_| (m.get(), m.get(), Range { lo: m.get(), hi: m.get() })).collect();
        assert!(a.windows(2).all(|w| w[0].0 < w[1].0), "unsorted input map");
        let b = m.table();
        let c = m.table();
        m.end();
        (a, b, c)
    };

    let mut ext = std::mem::take(&mut d.ext);
    let mut v = Vars { index, ext: &mut ext, forward, cache: vec![NONE; n as usize] };

    let mut c = vec![];
    let ng = f.get();
    assert_eq!(ng as usize, goals.len());
    let g: Vec<Id> = (0..ng)
        .map(|i| {
            let (user, scope) = goals[i as usize];
            let a = [v.map(f.get()) ^ 1, v.map(f.get())];
            c.clear();
            c.extend(a);
            normalize(&mut c);
            d.push(scope, Kind::Goal(user), &c, &a, &[])
        })
        .collect();

    let mut refs = vec![];
    let mut a = vec![];
    let mut s = vec![];
    for _ in 0..f.get() {
        c.clear();
        s.clear();
        for _ in 0..f.get() {
            c.push(v.map(f.get()));
        }
        let tag = f.get();
        let x = f.get();
        for _ in 0..f.get() {
            s.push((refs[f.get() as usize], v.map(f.get())));
        }

        if tag == 0 {
            assert!(s.is_empty());
            let (user, scope) = match inputs.binary_search_by_key(&x, |e| e.0) {
                Ok(i) => (inputs[i].1, inputs[i].2),
                Err(_) => (NONE, Range { lo: 1, hi: 0 }),
            };
            a.clone_from(&c);
            normalize(&mut c);
            refs.push(d.push(scope, Kind::Input(user), &c, &a, &[]));
        } else {
            let last = match tag {
                1 => refs[x as usize],
                2 => {
                    let y = v.map(x) & !1;
                    d.push(Range::ALL, Kind::Taut, &[y, y ^ 1], &[], &[])
                }
                3 => g[x as usize],
                _ => panic!("unknown tag in trace"),
            };
            s.push((last, NONE));
            normalize(&mut c);
            refs.push(d.push(d.common(&s), Kind::Learned, &c, &[], &s));
        }
    }
    drop(v);
    d.ext = ext;

    let count = f.get();
    assert_eq!(count as usize, qs.len());
    for i in 0..count {
        let j = f.get();
        let (user, req) = qs[i as usize];
        if user == NONE {
            continue;
        }
        assert_ne!(j, NONE, "requested query without UNSAT proof");
        let cl = refs[j as usize];
        let cap = d.lits(cl).into();
        d.queries.push(Query { user, req, cl, cap });
    }
    f.end();
}

/// Read a group of traces with their literal and clause maps. The Db proof
/// invariants need not hold yet. Replay to reduce after mapping.
pub fn read<'a>(files: impl Iterator<Item = (&'a str, &'a str)>) -> Db {
    let mut d = Db::default();
    let mut index = HashMap::new();
    for (trace, m) in files {
        append(&mut d, &mut index, trace, m);
    }
    d.check_queries(); // including scope support
    d.queries.sort_unstable_by_key(|q| q.user);
    assert!(!d.queries.windows(2).any(|w| w[0].user == w[1].user), "duplicate requested query ID");
    d.trim();
    d
}

pub fn write(path: &str, d: &Db) {
    let mut out = BufWriter::new(File::create_new(path).unwrap());
    let mut put = |x: u32| {
        out.write_all(&x.to_le_bytes()).unwrap();
    };

    put(id(d.n()));
    for i in d.ids() {
        let lits = d.export(i);
        put(id(lits.len()));
        for &l in lits {
            put(d.external(l));
        }
        let k = d.kind(i);
        match k {
            Kind::Input(user) | Kind::Goal(user) => {
                put(u32::from(k.goal()));
                put(user);
                put(d.scope(i).lo);
                put(d.scope(i).hi);
            }
            Kind::Taut => put(2),
            Kind::Learned => {
                put(3);
                let s = d.proof(i);
                put(id(s.len() - 1));
                for &(j, p) in s {
                    put(j);
                    if p != NONE {
                        put(d.external(p));
                    }
                }
            }
        }
    }
    put(id(d.queries.len()));
    for q in &d.queries {
        put(q.user);
        put(q.cl);
    }
    out.flush().unwrap();
}
