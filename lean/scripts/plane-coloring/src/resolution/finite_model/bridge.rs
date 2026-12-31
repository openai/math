//! Bridge metadata and registry.

use crate::finite_model::{
    binary::{self, In, Out, column},
    metadata::read_app,
    schema::{App, Schema},
};
use std::cmp::Reverse;

pub const VERSION: u32 = 1;
pub const NONE: u32 = u32::MAX;

pub fn idx(n: usize) -> u32 {
    n.try_into().unwrap()
}

/// Signed literal expressed as ground application and sign bit.
pub type Signed = (App, bool);

/// Clause justification from a rule instance.
#[derive(Debug)]
pub struct Reason {
    pub lot: u32, // lot index
    pub rule: App,
}
struct Var {
    lot: u32,
    global: bool,
    app: App,
}

/// Uses *old* variable and reason numbering (before rekey).
pub struct Bridge {
    pub lots: Vec<u32>,
    vars: Vec<Var>,
    reasons: Vec<Reason>,
    /// Output ID per query row; NONE for inactive.
    pub outputs: Vec<u32>,
}

impl Bridge {
    pub fn read(path: &str) -> Self {
        // See connect.rs.
        let mut r = binary::open(path);
        let b = Bridge {
            lots: (0..r.us()).map(|_| r.u32()).collect(),
            vars: (0..r.us())
                .map(|_| Var {
                    lot: r.arr::<1>()[0] as u32,
                    global: r.arr::<1>()[0] != 0,
                    app: read_app(&mut r),
                })
                .collect(),
            reasons: (0..r.us())
                .map(|_| Reason { lot: r.arr::<1>()[0] as u32, rule: read_app(&mut r) })
                .collect(),
            outputs: (0..r.us()).map(|_| r.u32()).collect(),
        };
        r.expect_end();
        assert!(b.lots.len() <= 256);
        b
    }

    pub fn nvars(&self) -> usize {
        self.vars.len()
    }

    pub fn reason(&self, id: u32) -> &Reason {
        &self.reasons[id as usize]
    }

    /// Decode literal from old numbering; check lot **index** and global flag.
    pub fn decode(&self, lot: u32, lit: u32) -> Signed {
        let var = &self.vars[(lit / 4) as usize];
        assert_eq!(var.lot, lot);
        assert_eq!(var.global, lit & 2 == 0);
        (var.app.clone(), lit & 1 != 0)
    }

    /// Compatibility preflight before satc.
    pub fn check_used(&self, s: &Schema, used: &[u8]) {
        let mut ev = s.eval();
        for (i, &flag) in used.iter().enumerate() {
            if flag != 0 {
                let v = &self.vars[i];
                let lot = self.lots[v.lot as usize];
                let sym = &s.syms[v.app.id as usize];
                assert!(
                    v.app.arg.bits() <= sym.params.width(),
                    "oversize variable for lot {lot}: {:?}",
                    v.app
                );
                assert!(
                    !v.global || ev.rigid(s, lot, &v.app),
                    "expected rigidity for lot {lot}: {:?}",
                    v.app
                );
            }
        }
    }
}

struct Page {
    sym: usize,
    vars: Vec<u32>,
    base: u32,
}

impl Page {
    fn size(&self) -> u32 {
        idx(self.vars.len()).next_power_of_two()
    }
}

pub struct Registry {
    pages: Vec<Page>,
    bound: u32,
}

/// Old→new or new→old.
pub struct Rename(Vec<u32>);
impl Rename {
    pub fn lit(&self, l: u32) -> u32 {
        let v = self.0[(l / 4) as usize];
        assert_ne!(v, NONE);
        4 * v + l % 4
    }
}

impl Registry {
    pub fn new(s: &Schema, b: &Bridge, used: &[u8]) -> Self {
        assert_eq!(used.len(), b.nvars());
        let mut pages: Vec<Page> =
            (0..s.syms.len()).map(|sym| Page { sym, vars: vec![], base: 0 }).collect();
        for (i, &flag) in used.iter().enumerate() {
            if flag != 0 {
                pages[b.vars[i].app.id as usize].vars.push(idx(i));
            }
        }
        pages.retain(|p| !p.vars.is_empty());
        if pages.is_empty() {
            pages.push(Page { sym: 0, vars: vec![], base: 0 });
        }

        // Largest first, ties by symbol ID.
        pages.sort_by_key(|p| Reverse(p.size()));
        let mut end = 0;
        for p in &mut pages {
            p.base = end;
            end += p.size();
            assert!(end < (1 << 30), "registry too large");
        }
        Registry { pages, bound: end }
    }

    fn pairs(&self) -> impl Iterator<Item = (u32, u32)> + '_ {
        self.pages
            .iter()
            .flat_map(|p| p.vars.iter().enumerate().map(move |(i, &v)| (v, p.base + idx(i))))
    }

    pub fn forward(&self, nvars: usize) -> Rename {
        let mut ren = vec![NONE; nvars];
        for (u, v) in self.pairs() {
            ren[u as usize] = v;
        }
        Rename(ren)
    }
    pub fn inverse(&self) -> Rename {
        let mut ren = vec![NONE; self.bound as usize];
        for (u, v) in self.pairs() {
            ren[v as usize] = u;
        }
        Rename(ren)
    }

    pub fn write(&self, s: &Schema, b: &Bridge, path: &str) {
        let count: usize = self.pages.iter().map(|p| p.vars.len()).sum();
        eprintln!("registry vars: {count}, pages: {}, bound: {}", self.pages.len(), self.bound);
        let mut w = binary::truncate(path);
        w.u32(VERSION);
        w.us(b.lots.len());
        column(&mut w, 32, &b.lots, |&v| v);
        w.us(self.pages.len());
        for p in &self.pages {
            let k = p.size().ilog2();
            let width = s.syms[p.sym].params.width();
            w.us(p.sym);
            w.u32(k);
            w.u32(p.base >> k);
            w.us(p.vars.len());
            w.us(width);
            column(&mut w, width, &p.vars, |&i| b.vars[i as usize].app.arg.clone());
        }
        w.sync();
    }
}
