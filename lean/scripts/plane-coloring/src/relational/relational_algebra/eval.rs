//! Evaluate a term graph on blocks of assignments.
pub(crate) mod external;

use super::*;
use bv::lo;

mod rank;

/// A program may be run on scalar inputs or columns of inputs (faster).
/// Construction materializes tables read.
#[derive(Clone)]
pub struct Program {
    words: usize,
    inputs: Vec<Slot>,
    outputs: Vec<Slot>,
    code: Vec<Instr>,
}

#[derive(Clone, Copy)]
struct Slot {
    base: usize,
    w: usize,
    limbs: usize,
}
#[derive(Clone)]
struct Instr {
    r: Slot,
    node: Node<Slot>,
    table: Option<Rc<Column>>,
    rank: Option<rank::Search>,
}

impl Program {
    /// Inputs are replaced as atomic terms wherever they occur (last
    /// replacement wins in case of duplicates); no free variables may remain.
    pub fn new(inputs: &[Tm], outputs: &[Tm]) -> Self {
        let mut prog = Program { words: 1, inputs: vec![], outputs: vec![], code: vec![] };
        let mut slots = HashMap::new();
        for t in inputs {
            let s = prog.alloc(t.w());
            prog.inputs.push(s);
            slots.insert(*t, s);
        }
        for t in outputs {
            let s = prog.compile(*t, &mut slots);
            prog.outputs.push(s);
        }
        prog
    }

    fn alloc(&mut self, w: usize) -> Slot {
        let limbs = w.div_ceil(64);
        let base = self.words;
        self.words += limbs;
        Slot { base, w, limbs }
    }

    fn compile(&mut self, t: Tm, slots: &mut HashMap<Tm, Slot>) -> Slot {
        if let Some(&r) = slots.get(&t) {
            return r;
        }
        let node = t.node().map(|x| self.compile(x, slots));
        let table = match node {
            Node::Var(..) => panic!("free variable {:?}", t.node()),
            Node::Row(t, _) | Node::Rank(t, _) => Some(t.data()),
            _ => None,
        };
        let r = self.alloc(t.w());
        let rank = if let Node::Rank(t, _) = node { Some(rank::search(t)) } else { None };
        self.code.push(Instr { r, node, table, rank });
        slots.insert(t, r);
        r
    }

    pub fn scalar(&self, inputs: &[Bv]) -> Vec<Bv> {
        assert_eq!(inputs.len(), self.inputs.len());
        let mut mem = vec![0; self.words];
        for (v, s) in inputs.iter().zip(&self.inputs) {
            assert_eq!(v.w(), s.w);
            mem[s.base..s.base + s.limbs].copy_from_slice(v.words());
        }
        for instr in &self.code {
            instr.run(1, &mut mem);
        }
        let view = View { n: 1, mem: &mem };
        self.outputs.iter().map(|&s| view.get(s, 0)).collect()
    }

    pub fn eval(&self, n: usize, inputs: &[&Column]) -> Vec<Column> {
        assert_eq!(inputs.len(), self.inputs.len());
        for (v, s) in inputs.iter().zip(&self.inputs) {
            assert_eq!(v.w(), s.w);
            assert_eq!(v.len(), n);
        }
        self.batch(n, |v, i, beg, k, limb| {
            for j in 0..k {
                v[j] = inputs[i].word(beg + j, limb);
            }
        })
    }

    fn batch(
        &self,
        n: usize,
        mut load: impl FnMut(&mut [u64], usize, usize, usize, usize),
    ) -> Vec<Column> {
        let mut out: Vec<_> = self.outputs.iter().map(|s| Column::with_capacity(s.w, n)).collect();
        let block = ((1 << 17) / self.words).clamp(64, 512);
        let mut mem = vec![0; self.words * block.min(n)];
        let mut tmp = vec![];
        for beg in (0..n).step_by(block) {
            let k = block.min(n - beg);
            for (i, s) in self.inputs.iter().enumerate() {
                for limb in 0..s.limbs {
                    let p = (s.base + limb) * k;
                    load(&mut mem[p..p + k], i, beg, k, limb);
                }
            }
            for instr in &self.code {
                instr.run(k, &mut mem);
            }
            for (col, s) in out.iter_mut().zip(&self.outputs) {
                if s.limbs == 1 {
                    for x in &mem[s.base * k..(s.base + 1) * k] {
                        col.push_words(std::slice::from_ref(x));
                    }
                } else {
                    tmp.resize(s.limbs, 0);
                    for j in 0..k {
                        for limb in 0..s.limbs {
                            tmp[limb] = mem[(s.base + limb) * k + j];
                        }
                        col.push_words(&tmp);
                    }
                }
            }
        }
        out
    }
}

thread_local! {
    static CACHE: RefCell<HashMap<Table,Rc<Column>>> = RefCell::default();
}

/// Clears materialized-data cache for all map tables (not literals)
/// and rank-search cache. An existing Program can retain its tables/indexes.
pub fn forget_all() {
    CACHE.with_borrow_mut(|m| m.clear());
    rank::forget_all();
}

impl Table {
    pub fn data(self) -> Rc<Column> {
        if let Some(v) = CACHE.with_borrow(|m| m.get(&self).cloned()) {
            return v;
        }
        let body = match self.source() {
            Source::Lit(c) | Source::Input(c) => return c,
            Source::Map(body) => body,
        };
        let n = self.n();
        let vals = Program::new(&[Tm::index(n)], &[body])
            .batch(n, |v, _, beg, _, _| {
                for (j, x) in v.iter_mut().enumerate() {
                    *x = (beg + j) as u64;
                }
            })
            .pop()
            .unwrap();
        let vals = Rc::new(vals);
        CACHE.with_borrow_mut(|m| m.insert(self, vals.clone()));
        vals
    }
}

impl Tm {
    pub fn eval(self, vars: impl FnMut(Tm) -> Bv) -> Bv {
        let inputs = self.vars();
        Program::new(&inputs, &[self])
            .scalar(&inputs.into_iter().map(vars).collect::<Vec<_>>())
            .pop()
            .unwrap()
    }
}

#[derive(Clone, Copy)]
struct View<'a> {
    n: usize,
    mem: &'a [u64],
}
impl<'a> View<'a> {
    fn limb(self, s: Slot, j: usize) -> &'a [u64] {
        let p = if j < s.limbs { (s.base + j) * self.n } else { 0 };
        &self.mem[p..p + self.n]
    }
    fn raw(self, s: Slot) -> &'a [u64] {
        &self.mem[s.base * self.n..(s.base + s.limbs) * self.n]
    }
    fn get(self, s: Slot, i: usize) -> Bv {
        Bv::from_fn(s.w, |j| self.limb(s, j)[i])
    }
    fn nat(self, s: Slot, i: usize) -> usize {
        for j in 1..s.limbs {
            if self.limb(s, j)[i] != 0 {
                return usize::MAX;
            }
        }
        let x = self.limb(s, 0)[i];
        usize::try_from(x).unwrap_or(usize::MAX)
    }
    fn field(self, z: &mut [u64], x: Slot, start: usize) {
        let (j, r) = (start / 64, start % 64);
        let l = self.limb(x, j);
        if r == 0 {
            z.copy_from_slice(l);
        } else {
            bin(z, l, self.limb(x, j + 1), |a, b| (a >> r) | (b << (64 - r)));
        }
    }
}

fn bin(z: &mut [u64], x: &[u64], y: &[u64], f: impl Fn(u64, u64) -> u64) {
    for ((z, &x), &y) in z.iter_mut().zip(x).zip(y) {
        *z = f(x, y);
    }
}

impl Instr {
    fn run(&self, n: usize, mem: &mut [u64]) {
        use Node::*;
        let r = self.r;
        if r.limbs == 0 {
            return;
        }
        let (input, z) = mem.split_at_mut(r.base * n);
        let v = View { n, mem: input };
        let z = &mut z[..n * r.limbs];
        match self.node {
            Call(op, x) => {
                external::run(op, x, r, n, mem, None);
                return;
            }
            Var(..) => unreachable!(),
            Lit(ref x) => {
                for (a, &b) in z.chunks_mut(n).zip(x.words()) {
                    a.fill(b);
                }
            }
            Row(_, x) => v.gather(z, self.table.as_ref().unwrap(), x),
            Rank(_, x) => v.rank(z, self, x),

            App(h, l) => {
                for (j, a) in z.chunks_mut(n).enumerate() {
                    if 64 * j >= l.w {
                        v.field(a, h, 64 * j - l.w);
                    } else if l.w - 64 * j >= 64 {
                        a.copy_from_slice(v.limb(l, j));
                    } else {
                        bin(a, v.limb(l, j), v.limb(h, 0), |x, y| x | (y << (l.w - 64 * j)));
                    }
                }
            }
            Extract(start, _, x) => {
                for (j, a) in z.chunks_mut(n).enumerate() {
                    v.field(a, x, start.saturating_add(64 * j));
                }
            }

            Mux(c, x, y) => {
                for (j, a) in z.chunks_mut(n).enumerate() {
                    for (((z, &c), &x), &y) in
                        a.iter_mut().zip(v.raw(c)).zip(v.limb(x, j)).zip(v.limb(y, j))
                    {
                        *z = if c != 0 { x } else { y };
                    }
                }
            }
            Not(x) => {
                for (a, &b) in z.iter_mut().zip(v.raw(x)) {
                    *a = !b;
                }
            }
            And(x, y) => bin(z, v.raw(x), v.raw(y), |x, y| x & y),
            Or(x, y) => bin(z, v.raw(x), v.raw(y), |x, y| x | y),
            Xor(x, y) => bin(z, v.raw(x), v.raw(y), |x, y| x ^ y),

            Eq(x, y) => {
                bin(z, v.limb(x, 0), v.limb(y, 0), |x, y| (x == y) as u64);
                for j in 1..x.limbs {
                    for ((z, x), y) in z.iter_mut().zip(v.limb(x, j)).zip(v.limb(y, j)) {
                        *z &= (x == y) as u64;
                    }
                }
            }
            Ult(x, y) => {
                bin(z, v.limb(x, 0), v.limb(y, 0), |x, y| (x < y) as u64);
                for j in 1..x.limbs {
                    for ((z, x), y) in z.iter_mut().zip(v.limb(x, j)).zip(v.limb(y, j)) {
                        if x != y {
                            *z = (x < y) as u64;
                        }
                    }
                }
            }

            Add(x, y) if r.limbs == 1 => bin(z, v.raw(x), v.raw(y), u64::wrapping_add),
            Sub(x, y) if r.limbs == 1 => bin(z, v.raw(x), v.raw(y), u64::wrapping_sub),
            Mul(x, y) if r.limbs == 1 => bin(z, v.raw(x), v.raw(y), u64::wrapping_mul),
            Udiv(x, y) if r.limbs == 1 => {
                bin(z, v.raw(x), v.raw(y), |x, y| x.checked_div(y).unwrap_or(0))
            }
            Umod(x, y) if r.limbs == 1 => {
                bin(z, v.raw(x), v.raw(y), |x, y| x.checked_rem(y).unwrap_or(x))
            }
            Shl(x, y) if r.limbs == 1 && y.limbs <= 1 => {
                bin(z, v.raw(x), v.limb(y, 0), |x, y| if y >= 64 { 0 } else { x << y })
            }
            Lshr(x, y) if r.limbs == 1 && y.limbs <= 1 => {
                bin(z, v.raw(x), v.limb(y, 0), |x, y| if y >= 64 { 0 } else { x >> y })
            }

            // Less frequent.
            _ => {
                for i in 0..n {
                    let q = match self.node {
                        Add(x, y) => v.get(x, i).add(&v.get(y, i)),
                        Sub(x, y) => v.get(x, i).sub(&v.get(y, i)),
                        Mul(x, y) => v.get(x, i).mul(&v.get(y, i)),
                        Udiv(x, y) => v.get(x, i).div_mod(&v.get(y, i)).0,
                        Umod(x, y) => v.get(x, i).div_mod(&v.get(y, i)).1,
                        Shl(x, y) => v.get(x, i).shl(v.nat(y, i)),
                        Lshr(x, y) => v.get(x, i).lshr(v.nat(y, i)),
                        _ => unreachable!(),
                    };
                    for (j, &a) in q.words().iter().enumerate() {
                        z[j * n + i] = a;
                    }
                }
            }
        }
        if r.w % 64 != 0 {
            for a in &mut z[(r.limbs - 1) * n..] {
                *a &= lo(r.w % 64);
            }
        }
    }
}

impl View<'_> {
    fn gather(self, z: &mut [u64], t: &Column, x: Slot) {
        if z.len() == self.n && x.limbs <= 1 && usize::BITS == 64 {
            for (a, &b) in z.iter_mut().zip(self.limb(x, 0)) {
                *a = t.word(b as usize, 0);
            }
            return;
        }
        for i in 0..self.n {
            let k = self.nat(x, i);
            for j in 0..z.len() / self.n {
                z[j * self.n + i] = t.word(k, j);
            }
        }
    }

    /// Batched binary search. As in branch-free lower_bound, choose
    /// endpoints anticipating that either branch leaves ceil(len/2)
    /// possibilities (with overlap).
    fn rank_slow(self, z: &mut [u64], t: &Column, x: Slot) {
        z.fill(0);
        let mut len = t.len() + 1; // number of possible outputs
        while len > 1 {
            let d = len / 2;
            // Compare t[z+d-1]: smaller implies answer >= z+d.
            if x.limbs == 1 {
                for (j, &k) in z.iter_mut().zip(self.raw(x)) {
                    *j += if t.word(*j as usize + d - 1, 0) < k { d as u64 } else { 0 };
                }
            } else {
                for (i, j) in z.iter_mut().enumerate() {
                    for p in (0..x.limbs).rev() {
                        let a = t.word(*j as usize + d - 1, p);
                        let b = self.limb(x, p)[i];
                        if a != b {
                            *j += if a < b { d as u64 } else { 0 };
                            break;
                        }
                    }
                }
            }
            len -= d;
        }
    }
}

pub(crate) mod decision;
