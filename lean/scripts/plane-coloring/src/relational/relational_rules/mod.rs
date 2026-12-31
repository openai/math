//! Read the relational rule system exported from Lean and instantiate its parameters.

use crate::relational_algebra::{Bv, Column, Node, Table, Tm};
use std::collections::BTreeMap;
use std::path::Path;

pub mod dlog;
mod schema;
pub use schema::*;

#[derive(Clone, Debug, Copy, PartialEq, Eq)]
pub enum Param {
    Scalar(usize),
    Table(usize),
}

/// Arguments to a frontend schema: scalar parameters must be closed
/// (no free variables); table parameters have arbitrary row count.
#[derive(Clone, Debug, Default)]
pub struct Args {
    pub scalars: BTreeMap<String, Tm>,
    pub tables: BTreeMap<String, Table>,
}

/// Header with hardcoded LUTs parsed. Remaining tokens decoded
/// upon instantiation (potentially multiple different parameters).
#[derive(Clone, Debug)]
pub struct Spec {
    pub ns: String,
    pub inputs: Vec<Table>,
    pub params: BTreeMap<String, Param>,
    code: String,
}

#[derive(Clone, Debug)]
pub struct Instance {
    pub ns: String,

    pub inputs: Vec<Table>,
    pub args: Args,
    pub schema: Schema,
    pub forwards: BTreeMap<String, dlog::Forward>,
    pub obligations: BTreeMap<String, Obligation>,
    pub scalars: BTreeMap<String, Scalar>,
}

/// Obligation to discharge via `crate::relational_algebra::Thm`. Statement exactly hyps, concl.
#[derive(Clone, Debug)]
pub struct Obligation {
    /// Var i for the i-th quantified input.
    pub vars: Vec<Tm>,
    pub hyps: Vec<Tm>,
    pub concl: Tm,
}

#[derive(Clone, Debug)]
pub struct Scalar {
    pub vars: Vec<Tm>,
    pub body: Tm,
}

impl Scalar {
    pub fn at(&self, args: &[Tm]) -> Tm {
        assert_eq!(args.len(), self.vars.len());
        self.body.subst(|v| match v.node() {
            Node::Var(_, i) => args[i],
            _ => unreachable!(),
        })
    }
}

impl Spec {
    pub fn read(path: impl AsRef<Path>) -> Self {
        Self::parse(&std::fs::read_to_string(path).unwrap())
    }

    pub fn parse(s: &str) -> Self {
        let mut p = Parser(s);
        assert_eq!(p.word(), "ra_front");
        let ns = p.string();
        let mut inputs = vec![];
        let mut params = BTreeMap::new();
        loop {
            match p.word() {
                "input" => inputs.push(p.input()),
                "scalar" => insert(&mut params, p.string(), Param::Scalar(p.num())),
                "table" => insert(&mut params, p.string(), Param::Table(p.num())),
                "code" => break,
                s => panic!("unknown header token {s}"),
            }
        }
        Self { ns, inputs, params, code: p.0.to_string() }
    }

    /// Extra arguments ignored.
    pub fn instantiate(&self, given: &Args) -> Instance {
        let mut args = Args::default();
        for (k, param) in &self.params {
            match *param {
                Param::Scalar(w) => {
                    let t = *given.scalars.get(k).unwrap_or_else(|| panic!("need scalar {k}"));
                    check(&[], &[(t, w)]);
                    args.scalars.insert(k.clone(), t);
                }
                Param::Table(w) => {
                    let t = *given.tables.get(k).unwrap_or_else(|| panic!("need table {k}"));
                    assert_eq!(t.w(), w, "{k}");
                    args.tables.insert(k.clone(), t);
                }
            }
        }
        let mut p = Parser(&self.code);
        let mut forwards = BTreeMap::new();
        let mut schema = Schema::default();
        let mut scalars = BTreeMap::new();
        let mut obligations = BTreeMap::new();
        let mut ts = Vec::new();
        loop {
            match p.word() {
                "tm" => ts.push(p.term(&ts, &args, &self.inputs)),
                "pred" => insert(&mut schema.preds, p.string(), p.num()),
                "forward" => insert(&mut forwards, p.string(), p.forward(&ts, &schema)),
                "rule" => insert(&mut schema.rules, p.string(), p.rule(&ts)),
                "scalar" => insert(&mut scalars, p.string(), p.scalar(&ts)),
                "obligation" => insert(&mut obligations, p.string(), p.obligation(&ts)),
                "end" => break,
                s => panic!("unknown opcode {s}"),
            }
        }
        schema.validate();
        Instance {
            ns: self.ns.clone(),
            inputs: self.inputs.clone(),
            args,
            schema,
            forwards,
            obligations,
            scalars,
        }
    }
}

fn insert<T>(m: &mut BTreeMap<String, T>, k: String, t: T) {
    assert!(m.insert(k, t).is_none());
}

struct Parser<'a>(&'a str);

impl<'a> Parser<'a> {
    fn word(&mut self) -> &'a str {
        let s = self.0.trim_ascii_start();
        assert!(!s.is_empty(), "unexpected EOF");
        let (word, rest) = s.split_once(|c: char| c.is_ascii_whitespace()).unwrap_or((s, ""));
        self.0 = rest;
        word
    }
    fn string(&mut self) -> String {
        self.word().to_string()
    }
    fn num(&mut self) -> usize {
        self.word().parse().unwrap()
    }

    // little endian words from hex token
    fn hex(&mut self) -> Vec<u64> {
        self.word()
            .as_bytes()
            .rchunks(16)
            .map(|s| u64::from_str_radix(std::str::from_utf8(s).unwrap(), 16).unwrap())
            .collect()
    }

    fn input(&mut self) -> Table {
        let n = self.num();
        let w = self.num();
        let data = self.hex();
        let bit = |i: usize| data.get(i / 64).map_or(0, |v| (v >> (i % 64)) & 1);
        Table::input(Column::from_fn(w, n, |i| {
            Bv::from_fn(w, |j| {
                let mut v = 0;
                for k in 0..64.min(w - 64 * j) {
                    v |= bit(i + n * (64 * j + k)) << k;
                }
                v
            })
        }))
    }

    fn vars(&mut self) -> Vec<Tm> {
        (0..self.num()).map(|i| Tm::var(self.num(), i)).collect()
    }

    fn term(&mut self, t: &[Tm], args: &Args, inputs: &[Table]) -> Tm {
        match self.word() {
            "var" => Tm::var(self.num(), self.num()),
            "lit" => {
                let w = self.num();
                let d = self.hex();
                Tm::lit(Bv::from_fn(w, |i| *d.get(i).unwrap_or(&0)))
            }
            "param" => args.scalars[self.word()],
            "row" => args.tables[self.word()].row(t[self.num()]),
            "lookup" => inputs[self.num()].row(t[self.num()]),
            "not" => t[self.num()].not(),
            "mux" => t[self.num()].mux(t[self.num()], t[self.num()]),
            "extract" => {
                let start = self.num();
                let len = self.num();
                t[self.num()].extract(start, len)
            }
            "app" => t[self.num()].app(t[self.num()]),
            "and" => t[self.num()].and(t[self.num()]),
            "or" => t[self.num()].or(t[self.num()]),
            "xor" => t[self.num()].xor(t[self.num()]),
            "eq" => t[self.num()].eqb(t[self.num()]),
            "ult" => t[self.num()].ult(t[self.num()]),
            "add" => t[self.num()].add(t[self.num()]),
            "sub" => t[self.num()].sub(t[self.num()]),
            "mul" => t[self.num()].mul(t[self.num()]),
            "udiv" => t[self.num()].udiv(t[self.num()]),
            "umod" => t[self.num()].umod(t[self.num()]),
            "shl" => t[self.num()].shl(t[self.num()]),
            "lshr" => t[self.num()].lshr(t[self.num()]),
            s => panic!("unknown term {s}"),
        }
    }

    fn scalar(&mut self, t: &[Tm]) -> Scalar {
        let vars = self.vars();
        let body = t[self.num()];
        check(&vars, &[(body, body.w())]);
        Scalar { vars, body }
    }

    fn obligation(&mut self, t: &[Tm]) -> Obligation {
        let vars = self.vars();
        let hyps: Vec<Tm> = (0..self.num()).map(|_| t[self.num()]).collect();
        let concl = t[self.num()];
        check(&vars, &hyps.iter().chain([&concl]).map(|&t| (t, 1)).collect::<Vec<_>>());
        Obligation { vars, hyps, concl }
    }

    fn rule(&mut self, t: &[Tm]) -> Rule {
        let pred = self.string();
        let play_w = self.num();
        let wit_w = self.num();
        let facts = (0..self.num())
            .map(|_| {
                let guard = t[self.num()];
                let op = self.word();
                let what = match op {
                    "atom" | "dec" => What::Atom {
                        pred: self.string(),
                        key: t[self.num()],
                        decreases: op == "dec",
                    },
                    "scalar" => What::Scalar(t[self.num()]),
                    _ => panic!("unknown fact {op}"),
                };
                Fact { guard, what }
            })
            .collect();
        Rule { pred, play_w, wit_w, facts }
    }
}

impl Instance {
    /// Emits the metadata string for Lean `ra_instance`, requesting exports
    /// from the corresponding RA roots.
    pub fn emit(
        &self,
        roots: &mut crate::relational_algebra::Roots,
        mut prove: impl FnMut(&str, &Obligation) -> crate::relational_algebra::Thm,
    ) -> String {
        use std::fmt::Write;
        let mut s = format!("{}\n", self.ns);
        for &t in &self.inputs {
            roots.table(t);
            writeln!(s, "input {}", t.id()).unwrap();
        }
        for (name, &t) in &self.args.scalars {
            roots.term(t);
            writeln!(s, "param {name} {}", t.id()).unwrap();
        }
        for (name, &t) in &self.args.tables {
            roots.table(t);
            writeln!(s, "param {name} {}", t.id()).unwrap();
        }
        for (name, obligation) in &self.obligations {
            let h = prove(name, obligation);
            assert_eq!(h.hyps(), obligation.hyps, "{name}");
            assert_eq!(h.concl(), obligation.concl, "{name}");
            roots.theorem(h);
            writeln!(s, "obligation {name} {}", h.id()).unwrap();
        }
        s
    }
}
