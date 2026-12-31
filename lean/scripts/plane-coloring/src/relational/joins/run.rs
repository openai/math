//! Support executor. Expands a planned program lazily and retains it for
//! further batches (different seed sets).

use crate::joins::{
    Error, Query,
    quick::{decision, norm},
    search::{Join, State, Step},
};
use crate::relational_algebra::{Column, Program, Tm};
use std::{collections::BTreeMap, rc::Rc};

mod index;

pub(crate) struct Runner {
    query: Query,
    seed: Tm,
    code: Vec<Instr>,
    done: Vec<bool>,
}

enum Instr {
    Pending(Box<State>),
    Fail(String),
    Dead,
    Next(usize),
    Models(Vec<(Tm, Tm)>),
    Filter { prog: crate::relational_algebra::Decision, costs: Vec<Option<usize>>, next: usize },
    Split { prog: Program, cost: Option<usize>, low: usize, high: usize },
    Join { left_key: Program, index: Rc<index::Index>, w: usize, next: usize },
}

struct Rows {
    n: usize,
    cols: Vec<Column>,
}

impl Rows {
    fn eval(&self, prog: &Program) -> Vec<Column> {
        prog.eval(self.n, &self.cols.iter().collect::<Vec<_>>())
    }
    fn select(&self, keep: &[usize]) -> Self {
        Self { n: keep.len(), cols: self.cols.iter().map(|x| x.select(keep)).collect() }
    }
}

impl Runner {
    pub fn new(query: Query, seed: Tm) -> Self {
        let mut r = Self { query, seed, code: vec![], done: vec![] };
        r.add(State::new(&r.query, vec![seed]));
        r
    }

    fn add(&mut self, s: State) -> usize {
        self.done.push(s.done());
        self.code.push(Instr::Pending(Box::new(s)));
        self.code.len() - 1
    }

    fn expand(&mut self, i: usize) {
        if !matches!(self.code[i], Instr::Pending(_)) {
            return;
        }
        // Leave a failure marker if e.g. expansion panics.
        let err = Instr::Fail("expansion interrupted".into());
        let Instr::Pending(s) = std::mem::replace(&mut self.code[i], err) else { unreachable!() };
        let vars: Vec<Tm> = s.cols().iter().enumerate().map(|(i, t)| Tm::var(t.w(), i)).collect();
        self.code[i] = match s.step(&self.query) {
            Err(e) => Instr::Fail(e),
            Ok(Step::Models(vals)) => Instr::Models(vals),
            Ok(Step::Theory(_log, next)) => next.map_or(Instr::Dead, |s| Instr::Next(self.add(s))),
            Ok(Step::Filter(tests, s)) if tests.is_empty() => Instr::Next(self.add(s)),
            Ok(Step::Filter(tests, s)) => {
                let tests: Vec<_> = tests.into_iter().map(|f| f.costed(&self.query)).collect();
                let (prog, labels) =
                    decision(&vars, tests.iter().map(|&(p, c)| (p, c.map(|(_, k)| k))));
                let costs = labels.into_iter().map(|j| tests[j].1.map(|d| d.0)).collect();
                Instr::Filter { prog, costs, next: self.add(s) }
            }

            Ok(Step::Split(pred, demand, lo, hi)) => {
                let mut out = vec![norm(pred)];
                let cost = demand.map(|(r, k)| {
                    out.push(norm(k));
                    r
                });
                Instr::Split {
                    prog: Program::new(&vars, &out),
                    cost,
                    low: self.add(lo),
                    high: self.add(hi),
                }
            }
            Ok(Step::Extend(Join { term, n, checks, key_left, key_right }, s)) => {
                let w = term.w();
                let index = index::scan(n, w, key_right, checks);

                Instr::Join {
                    left_key: Program::new(&vars, &[norm(key_left)]),
                    index,
                    w,
                    next: self.add(s),
                }
            }
        };
    }

    pub fn support(&mut self, seeds: &Column, dead_only: bool) -> Result<Vec<Column>, Error> {
        assert_eq!(seeds.w(), self.seed.w());
        if seeds.len() > self.query.cfg.max_rows {
            return Err(Error::Other("seed list exceeds max_rows".into()));
        }

        let mut demand: Vec<_> = self.query.rules.iter().map(|r| Column::new(r.key.w())).collect();
        let mut stack = vec![(0, Rows { n: seeds.len(), cols: vec![seeds.clone()] })];

        while let Some((i, mut rows)) = stack.pop() {
            if rows.n == 0 {
                continue;
            }
            if dead_only && self.done[i] {
                continue;
            }
            self.expand(i);
            match &self.code[i] {
                Instr::Pending(_) => unreachable!(),
                Instr::Fail(e) => return Err(Error::Other(e.clone())),
                Instr::Models(values) => {
                    let vars: Vec<_> =
                        rows.cols.iter().enumerate().map(|(i, c)| Tm::var(c.w(), i)).collect();
                    let outs: Vec<_> = values.iter().map(|e| e.1).collect();
                    let inputs: Vec<_> = rows.cols.iter().map(|c| c.get(0)).collect();
                    let vals = Program::new(&vars, &outs).scalar(&inputs);
                    let m: BTreeMap<_, _> = values.iter().map(|e| e.0).zip(vals).collect();
                    assert!(Tm::all(&self.query.hyps()).eval(|t| m[&t].clone()).to_bool());
                    assert_eq!(self.seed.eval(|t| m[&t].clone()), inputs[0]);
                    return Err(Error::Model(m));
                }
                Instr::Dead => {}
                Instr::Next(next) => stack.push((*next, rows)),
                Instr::Filter { prog, costs, next } => {
                    let mut keep = Vec::with_capacity(rows.n);
                    prog.eval(
                        rows.n,
                        &rows.cols.iter().collect::<Vec<_>>(),
                        |row, fail| match fail {
                            None => keep.push(row),
                            Some((j, Some(k))) => demand[costs[j].unwrap()].push(&k),
                            Some((_, None)) => (),
                        },
                    );
                    if keep.len() < rows.n {
                        rows = rows.select(&keep);
                    }
                    stack.push((*next, rows));
                }

                Instr::Split { prog, cost, low, high } => {
                    let out = rows.eval(prog);
                    let (a, b): (Vec<_>, Vec<_>) =
                        (0..rows.n).partition(|&x| out[0].word(x, 0) == 0);
                    if let Some(r) = *cost {
                        for &x in &b {
                            demand[r].push(&out[1].get(x));
                        }
                    }
                    if b.is_empty() {
                        stack.push((*low, rows));
                    } else if a.is_empty() {
                        stack.push((*high, rows));
                    } else {
                        stack.push((*low, rows.select(&a)));
                        stack.push((*high, rows.select(&b)));
                    }
                }
                Instr::Join { left_key, index, w, next } => {
                    let keys = rows.eval(left_key).pop().unwrap();
                    let (li, ri) = index.join(&keys, self.query.cfg.max_rows, *w)?;
                    rows = rows.select(&li);
                    rows.cols.push(ri);
                    stack.push((*next, rows));
                }
            }
        }
        for &i in &self.query.cfg.free {
            demand[i].push(&crate::relational_algebra::Bv::zero(0));
        }
        Ok(demand)
    }
}
