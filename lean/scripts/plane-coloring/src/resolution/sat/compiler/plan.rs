//! Schedule of SAT checker jobs (Plan), before expanding witnesses.
//!
//! Serialized sizes and derivation counts must fit in a `u32`.

use crate::sat::compiler::proof::*;

/// Packed bits, padded for decoder.
pub struct Bits(pub Vec<u8>);

impl Bits {
    pub fn new(n: usize) -> Self {
        Bits(vec![0; n.div_ceil(56) * 7])
    }

    pub fn set(&mut self, i: usize, bit: bool) {
        self.0[i / 8] |= (bit as u8) << (i % 8);
    }

    pub fn get(&self, i: usize) -> bool {
        self.0[i / 8] >> (i % 8) & 1 != 0
    }

    /// Set a lane in a column.
    pub fn lane(&mut self, at: usize, stride: usize, width: usize, x: u32) {
        for k in 0..width {
            self.set(at + k * stride, x >> k & 1 != 0);
        }
    }
}

pub fn bits(x: u32) -> usize {
    (32 - x.leading_zeros()) as usize
}

pub struct Format {
    pub literal_bits: usize,
    pub repetitions: Vec<usize>,
}

impl Format {
    pub fn new(p: &Proof) -> Self {
        let mut high = 2;
        let mut changes = 0;
        for i in p.ids() {
            for &lit in p.lits(i) {
                high = high.max(lit);
            }
            let cl = p.clause(i);
            for x in [cl.lo, cl.hi] {
                changes |= x ^ (x >> 1);
            }
        }
        let literal_bits = bits(high);
        let mut repetitions = Vec::new();
        let mut run = 0;
        for i in 0..32 {
            run += 1;
            if i == 31 || changes >> i & 1 != 0 {
                repetitions.push(run);
                run = 0;
            }
        }
        Self { literal_bits, repetitions }
    }

    pub fn endpoint(&self, x: u32) -> u32 {
        let mut y = 0;
        let mut pos = 0;
        for (i, &n) in self.repetitions.iter().enumerate() {
            y |= (x >> pos & 1) << i;
            pos += n;
        }
        y
    }
}

pub struct Block {
    pub clauses: Box<[Id]>,
    pub rows: usize,
}

pub type Bid = usize;
pub type Bundle = Vec<Bid>;

pub enum Rule {
    Derive { cells: usize },
    Copy,
    Taut,
}

pub struct Step {
    pub id: usize,
    pub sources: Bundle,
    pub targets: Bundle,
    pub filter: Option<Bits>,
    pub rule: Rule,
}

pub struct Link {
    pub id: usize,
    pub blocks: Bundle,
    pub offset: u32,
}

pub struct Plan {
    pub format: Format,
    pub blocks: Vec<Block>,
    pub input: Vec<Link>,
    pub output: Vec<Link>,
    pub steps: Vec<Step>,
}

impl Plan {
    pub fn new(format: Format) -> Self {
        Self { format, blocks: vec![], input: vec![], output: vec![], steps: vec![] }
    }

    pub fn block(&mut self, p: &Proof, clauses: &[Id]) -> Bid {
        let id = self.blocks.len();
        let rows = clauses.iter().map(|&i| p.rows(i)).sum();
        self.blocks.push(Block { clauses: clauses.into(), rows });
        id
    }

    pub fn step(&mut self, sources: Bundle, targets: Bundle, filter: Option<Bits>, rule: Rule) {
        let id = self.steps.len();
        self.steps.push(Step { id, sources, targets, filter, rule });
    }

    pub fn size(&self, blocks: &[Bid]) -> usize {
        blocks.iter().map(|&b| self.blocks[b].clauses.len()).sum()
    }

    pub fn rows(&self, blocks: &[Bid]) -> usize {
        blocks.iter().map(|&b| self.blocks[b].rows).sum()
    }

    pub fn concat<'a>(&'a self, blocks: &'a [Bid]) -> impl Iterator<Item = Id> + 'a {
        blocks.iter().flat_map(move |&b| self.blocks[b].clauses.iter().copied())
    }

    pub fn filtered<'a>(&'a self, s: &'a Step) -> impl Iterator<Item = Id> + 'a {
        self.concat(&s.sources)
            .enumerate()
            .filter_map(move |(i, x)| s.filter.as_ref().is_none_or(|m| m.get(i)).then_some(x))
    }
}
