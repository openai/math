//! Reachability for whichever columns get used, in batches.

use super::*;
use std::cell::OnceCell;

pub(super) struct Batch {
    gates: Vec<Set>,
    // [0] backward, [1] forward
    marks: [Vec<Set>; 2],
}

impl Batch {
    fn blank(a: &Staff) -> Self {
        Self { gates: vec![Set::ZERO; a.notes()], marks: from_fn(|_| vec![Set::ZERO; a.keys()]) }
    }

    fn add_gates(&mut self, a: &Staff, s: &Snapshot, col: Col, k: usize) {
        let l = a.l;
        for y in 0..l.count() {
            if s.live[y] {
                for d in 0..12 {
                    if s.carries(l, col, y, d) {
                        self.gates[a.index(l.project(a.i, y, d))].add(k);
                    }
                }
            }
        }
    }

    #[inline]
    fn arc(&mut self, a: &Staff, edges: &mut Vec<Edge>, o: Oriented, sh: &Shape) {
        let gates = &self.gates;
        let mut w = Set::ONE;
        for j in 0..6 {
            w = w & gates[sh.notes[j] + a.pipe(o, j)];
            if !w.any() {
                return;
            }
        }
        let l = a.key(sh, o, 0);
        let r = a.key(sh, o, 1);
        if sh.seed {
            self.marks[0][l] = self.marks[0][l] | w;
            self.marks[1][r] = self.marks[1][r] | w;
        } else if l != r {
            edges.push(Edge { a: l, b: r, w });
        }
    }

    fn solve(&mut self, a: &Staff, s: &Snapshot, pin: bool) {
        let mut edges = vec![];
        let mut test = |id, z| {
            if pin {
                let (sh, j) = a.slot(z, a.l.geo.pin(z));
                self.arc(a, &mut edges, Oriented { id, offset: 0 }.undo(j), sh);
            } else {
                for offset in 0..6 {
                    let z0 = a.l.geo.shift(z, a.site.step(offset as usize));
                    for delta in 0..2 {
                        self.arc(a, &mut edges, Oriented { id, offset }, a.shape(z0, delta));
                    }
                }
            }
        };
        if let Some(b) = &s.beats[a.i] {
            for &(id, z) in &b.items {
                if a.clash(id).is_none() {
                    test(id, z);
                }
            }
        } else {
            for &id in a.site.e.track.unwrap() {
                if a.clash(id).is_none() {
                    for z in 0..a.l.geo.nz() {
                        test(id, z);
                    }
                }
            }
        }
        let [b, f] = &mut self.marks;
        flood(f, b, &edges);
    }
}

#[derive(Clone, Copy)]
pub(super) struct Info<'a> {
    batch: &'a Batch,
    k: usize,
    pub col: Col,
}

impl Info<'_> {
    pub fn gate(self, n: usize) -> bool {
        self.batch.gates[n].get(self.k)
    }
    pub fn reach(self, j: usize, key: usize) -> bool {
        self.batch.marks[j][key].get(self.k)
    }
}

/// Parallel stage context.
pub(super) struct Phase<'a> {
    pub a: Staff<'a>,
    pub st: &'a Stage,

    pub pin: bool,
    batches: Vec<OnceCell<Batch>>,
    /// Inverse map (pipe,z) → input symbols.
    symbols: HashMap<(u16, Z), Vec<X>>,
    on: HashMap<(u16, Z), bool>,
}

impl<'a> Phase<'a> {
    pub fn new(a: Staff<'a>, st: &'a Stage, pin: bool) -> Self {
        let count = a.l.count();
        let n = if pin { 1 } else { count.div_ceil(B) };
        let batches = (0..n).map(|_| OnceCell::new()).collect();
        let mut symbols = HashMap::new();
        let mut on = HashMap::new();
        for x in 0..count {
            let key = (short(a.site.e.p[x]), a.l.z[x]);
            symbols.entry(key).or_insert_with(Vec::new).push(x);
            *on.entry(key).or_insert(false) |= st.pre.live[x];
        }
        Self { a, st, pin, batches, symbols, on }
    }

    pub fn info(&self, col: Col) -> Info<'_> {
        assert_eq!(self.pin, col.is_none());
        let i = col.unwrap_or(0);
        let batch = self.batches[i / B].get_or_init(|| {
            let mut b = Batch::blank(&self.a);
            if self.pin {
                b.add_gates(&self.a, &self.st.pre, None, 0);
            } else {
                let lo = i - i % B;
                for x in lo..self.a.l.count().min(lo + B) {
                    b.add_gates(&self.a, &self.st.pre, Some(x), x - lo);
                }
            }
            b.solve(&self.a, &self.st.pre, self.pin);
            b
        });
        Info { batch, k: i % B, col }
    }

    pub fn symbols(&self, p: u16, z: Z) -> &[X] {
        self.symbols.get(&(p, z)).map(Vec::as_slice).unwrap_or(&[])
    }

    pub fn global(&self, n: Note) -> bool {
        !self.a.l.node() && !self.on.get(&(n.p, n.z)).copied().unwrap_or(false)
    }
}
