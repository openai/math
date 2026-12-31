//! Return the payload of the first failed test. Share the execution plan of the dense
//! evaluator, stopping as soon as the result is known.

use super::*;

/// Like [Program], but each row only reports the first failed predicate.
/// Used to classify in planner filtering.
pub struct Decision {
    prog: Program,
    tests: Vec<(Slot, Option<Slot>)>,
    needs: Vec<Need>,
    // For each base address of a computed Slot: defining instruction.
    producer: Vec<usize>,
}

/// Slot base address, using 0 (reserved zero limb) for width-zero.
fn addr(s: Slot) -> usize {
    if s.w == 0 { 0 } else { s.base }
}

#[derive(Clone, Copy)]
enum Need {
    Both(usize, usize),
    /// Need first bit; then depending on that, second (true) or third (false).
    Branch(usize, usize, usize),
}

impl Need {
    fn new(node: Node<usize>, w: usize) -> Self {
        match node {
            Node::And(x, y) if w == 1 => Need::Branch(x, y, 0),
            Node::Or(x, y) if w == 1 => Need::Branch(x, 0, y),
            Node::Mux(x, y, z) => Need::Branch(x, y, z),
            _ => {
                let mut pair = [0; 2];
                let mut i = 0;
                node.map(|x| {
                    pair[i] = x;
                    i += 1;
                });
                Need::Both(pair[0], pair[1])
            }
        }
    }
}

impl Decision {
    /// Tests are one-bit predicates with optional payload expression.
    pub fn new(inputs: &[Tm], tests: &[(Tm, Option<Tm>)]) -> Self {
        let mut out = Vec::with_capacity(tests.len());
        for &(p, k) in tests {
            assert_eq!(p.w(), 1);
            out.push(p);
            if let Some(k) = k {
                out.push(k);
            }
        }
        let mut prog = Program::new(inputs, &out);
        let mut slots = std::mem::take(&mut prog.outputs).into_iter();
        let tests = tests
            .iter()
            .map(|&(_, k)| {
                let p = slots.next().unwrap();
                (p, k.map(|_| slots.next().unwrap()))
            })
            .collect();
        let mut needs = Vec::with_capacity(prog.code.len());
        let mut producer = vec![usize::MAX; prog.words];
        for (i, ins) in prog.code.iter().enumerate() {
            needs.push(Need::new(ins.node.clone().map(addr), ins.r.w));
            if ins.r.w > 0 {
                producer[ins.r.base] = i;
            }
        }
        Self { prog, tests, needs, producer }
    }

    /// Emit one classification per row, in order. If any test fails,
    /// reports (first failed index, optional payload).
    pub fn eval(
        &self,
        n: usize,
        inputs: &[&Column],
        emit: impl FnMut(usize, Option<(usize, Option<Bv>)>),
    ) {
        assert_eq!(inputs.len(), self.prog.inputs.len());
        for (v, s) in inputs.iter().zip(&self.prog.inputs) {
            assert_eq!(v.w(), s.w);
            assert_eq!(v.len(), n);
        }
        self.run(
            n,
            |beg, i, j, out| {
                for (r, x) in out.iter_mut().enumerate() {
                    *x = inputs[i].word(beg + r, j);
                }
            },
            emit,
        )
    }

    /// Single index column (must fit in input width).
    pub fn scan(&self, n: usize, emit: impl FnMut(usize, Option<(usize, Option<Bv>)>)) {
        assert_eq!(self.prog.inputs.len(), 1);
        assert!(bits(n.saturating_sub(1)) <= self.prog.inputs[0].w);
        assert!(usize::BITS <= 64);
        self.run(
            n,
            |beg, _, j, out| {
                if j == 0 {
                    for (r, x) in out.iter_mut().enumerate() {
                        *x = (beg + r) as u64;
                    }
                } else {
                    out.fill(0);
                }
            },
            emit,
        )
    }
    fn run(
        &self,
        n: usize,
        mut load: impl FnMut(usize, usize, usize, &mut [u64]),
        mut emit: impl FnMut(usize, Option<(usize, Option<Bv>)>),
    ) {
        let mut s = SCRATCH.with_borrow_mut(Vec::pop).unwrap_or_default();
        for beg in (0..n).step_by(64) {
            let size = 64.min(n - beg);
            s.start(self.prog.words, size);
            let mut todo = lo(size);

            for (i, input) in self.prog.inputs.iter().enumerate() {
                s.have[addr(*input)] = todo;
                for j in 0..input.limbs {
                    let p = (input.base + j) * size;
                    load(beg, i, j, &mut s.mem[p..p + size]);
                }
            }

            let mut failed = [usize::MAX; 64];
            for (j, &(p, key)) in self.tests.iter().enumerate() {
                self.force(p.base, &mut s, todo);
                let yes = s.bits(p.base);
                let batch = todo & !yes;
                if batch != 0 {
                    if let Some(key) = key {
                        self.force(addr(key), &mut s, batch);
                    }
                    each(batch, |r| failed[r] = j);
                    todo &= yes;
                    if todo == 0 {
                        break;
                    }
                }
            }

            let view = View { n: size, mem: &s.mem };
            for (r, &j) in failed[..size].iter().enumerate() {
                emit(beg + r, self.tests.get(j).map(|&(_, key)| (j, key.map(|s| view.get(s, r)))));
            }
        }
        SCRATCH.with_borrow_mut(|pool| pool.push(s));
    }

    /// Invariant: computed masks only grow. On these lanes contents are
    /// correct. Other lanes can hold arbitrary bits.
    ///
    /// Can reuse dense execution even with partially known operands:
    /// for AND/OR (one bit), junk in the other operand does not matter
    /// when we short-circuit; for Mux the unused operand is ignored.
    /// Other ops require all operands known on target lanes.
    #[inline]
    fn force(&self, i: usize, s: &mut Scratch, want: u64) -> u64 {
        let old = s.have[i];
        let missing = want & !old;
        if missing == 0 { old } else { self.fill(i, s, missing) }
    }

    #[inline(never)]
    fn fill(&self, i: usize, s: &mut Scratch, missing: u64) -> u64 {
        let j = self.producer[i];
        let known = match self.needs[j] {
            Need::Both(x, y) => {
                let a = self.force(x, s, missing);
                let b = self.force(y, s, missing);
                a & b
            }
            Need::Branch(c, x, y) => {
                let a = self.force(c, s, missing);
                let bits = s.bits(c);
                let b = self.force(x, s, missing & bits);
                let d = self.force(y, s, missing & !bits);
                a & ((b & bits) | (d & !bits))
            }
        };
        let ins = &self.prog.code[j];
        if let Node::Call(op, x) = ins.node {
            external::run(op, x, ins.r, s.n, &mut s.mem, Some(missing));
            s.have[i] |= missing;
            return s.have[i];
        }
        if let Node::Rank(_, x) = ins.node
            && missing != lo(s.n)
        {
            s.rank(ins, x, missing);
            s.have[i] |= missing;
        } else {
            ins.run(s.n, &mut s.mem);
            s.have[i] = known;
        }
        s.have[i]
    }
}

fn each(mut mask: u64, mut f: impl FnMut(usize)) {
    while mask != 0 {
        let r = mask.trailing_zeros() as usize;
        f(r);
        mask &= mask - 1;
    }
}

#[derive(Default)]
struct Scratch {
    n: usize,
    mem: Vec<u64>,
    have: Vec<u64>,
    tmp: Vec<u64>, // for rank compaction
}

thread_local! {
    // Reuse spare buffer when available.
    static SCRATCH: RefCell<Vec<Scratch>> = RefCell::default();
}
impl Scratch {
    fn start(&mut self, words: usize, n: usize) {
        self.n = n;
        if self.mem.len() < words * n {
            self.mem.resize(words * n, 0);
        }
        self.mem[..n].fill(0);
        if self.have.len() < words {
            self.have.resize(words, 0);
        }
        self.have[..words].fill(0);
        self.have[0] = lo(n);
    }

    fn bits(&self, i: usize) -> u64 {
        let xs = &self.mem[i * self.n..(i + 1) * self.n];
        let mut out = 0;
        for (j, &x) in xs.iter().enumerate() {
            out |= (x & 1) << j;
        }
        out
    }

    /// Run on compacted lanes. `ins.r` has exactly one limb.
    #[inline(never)]
    fn rank(&mut self, ins: &Instr, x: Slot, mask: u64) {
        let n = mask.count_ones() as usize;
        self.tmp.clear();
        self.tmp.resize(n, 0); // zero limb
        for j in 0..x.limbs {
            let p = (x.base + j) * self.n;
            each(mask, |r| self.tmp.push(self.mem[p + r]));
        }
        let mut out = [0; 64];
        let view = View { n, mem: &self.tmp };
        view.rank(&mut out[..n], ins, Slot { base: 1, ..x });
        let mut k = 0;
        each(mask, |r| {
            self.mem[ins.r.base * self.n + r] = out[k];
            k += 1;
        });
    }
}

#[test]
fn matches_dense() {
    for w in [0, 1, 12, 65, 128] {
        let i = Tm::var(20, 0);
        let data = Table::lit(Column::from_fn(w, 100, |k| Bv::new(w, k)));
        let r = data.rank(i.extract(2, w));
        let x = i.resize(w);
        let y = data.row(r);

        let mut tests = vec![];
        for j in 0usize..15 {
            let guard = i.extract(j % 7, 1);
            let mux = guard.mux(x, y);
            let hit = r.resize(20).add(i).extract(j % 4, 5).eqb(Tm::nat(5, j));
            let payload = if j % 3 == 1 { x.udiv(y) } else { mux.xor(y) };
            tests.push((guard.and(hit).not(), Some(payload)));
        }
        tests.push((i.extract(2, 1), Some(y.mul(x))));
        let mut out: Vec<_> = tests.iter().map(|x| x.0).collect();
        out.extend(tests.iter().map(|x| x.1.unwrap()));
        let dense = Program::new(&[i], &out);
        let lazy = Decision::new(&[i], &tests);
        for n in [31, 256, 3003, 63] {
            let idx = Column::from_fn(20, n, |k| Bv::new(20, k));
            let vals = dense.eval(n, &[&idx]);
            lazy.scan(n, |row, got| {
                let expect = vals[..tests.len()]
                    .iter()
                    .position(|v| v.word(row, 0) == 0)
                    .map(|j| (j, Some(vals[tests.len() + j].get(row))));
                assert_eq!(expect, got);
            });
        }
    }
}
