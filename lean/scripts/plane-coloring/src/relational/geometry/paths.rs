//! Extend a set of representative pairs to paths of square configurations.

use super::*;

pub(super) fn transpose(a: &mut [u64; 64]) {
    let mut mask = (1u64 << 32) - 1;
    let mut d = 32;
    while d > 0 {
        for j in (0..64).step_by(2 * d) {
            for i in j..j + d {
                let t = ((a[i] >> d) ^ a[i + d]) & mask;
                a[i] ^= t << d;
                a[i + d] ^= t;
            }
        }
        d /= 2;
        mask ^= mask << d;
    }
}

pub(super) const PRE: I = 0;

pub(super) const EQ: I = 1;

pub(super) const POST: I = 2;

pub(super) type Block = [Set; 3];

#[derive(Clone)]
pub(super) struct Relation {
    pub(super) n: I,
    pub(super) batch: Vec<Vec<Block>>,
}

impl Relation {
    pub(super) fn new(n: I) -> Self {
        Self { n, batch: vec![vec![Block::default(); n]; n.div_ceil(B)] }
    }
    pub(super) fn get(&self, x: I, y: I, k: I) -> bool {
        self.batch[y / B][x][k].get(y % B)
    }

    pub(super) fn meet(&mut self) {
        let n = self.n;
        for k in 0..3 {
            for x in (0..n).step_by(64) {
                for y in (0..n).step_by(64) {
                    let mut a = [0; 64];
                    for i in x..n.min(x + 64) {
                        a[i - x] = self.batch[y / B][i][k].0[y % B / 64];
                    }
                    transpose(&mut a);
                    for j in y..n.min(y + 64) {
                        self.batch[x / B][j][2 - k].0[x % B / 64] &= a[j - y];
                    }
                }
            }
        }
    }
    pub(super) fn restrict(&self, old: &[I]) -> Self {
        // use consecutive runs within words
        let mut c = Self::new(old.len());
        let mut x = 0;
        while x < old.len() {
            let i = old[x];
            let mut k = 1;
            while x + k < old.len() && k < 64 - i % 64 && k < 64 - x % 64 && old[x + k] == i + k {
                k += 1;
            }
            let mask = u64::MAX >> (64 - k);
            let to = &mut c.batch[x / B];
            let fr = &self.batch[i / B];
            for (w, &y) in to.iter_mut().zip(old) {
                for j in 0..3 {
                    w[j].0[x % B / 64] |= ((fr[y][j].0[i % B / 64] >> (i % 64)) & mask) << (x % 64);
                }
            }
            x += k;
        }
        c
    }
}

pub(super) struct Edge {
    pub(super) a: I,
    pub(super) b: I,
    pub(super) w: Set,
}

pub(super) fn flood(f: &mut [Set], t: &mut [Set], e: &[Edge]) {
    loop {
        let mut grow = Set::ZERO;
        for &Edge { a, b, w } in e {
            let x = f[b];
            f[b] = x | (w & f[a]);
            grow = grow | (x ^ f[b]);
        }
        if !grow.any() {
            break;
        }
    }
    loop {
        let mut grow = Set::ZERO;
        for &Edge { a, b, w } in e.iter().rev() {
            let x = t[a];
            t[a] = x | (w & t[b]);
            grow = grow | (x ^ t[a]);
        }
        if !grow.any() {
            break;
        }
    }
}

#[derive(Clone, Copy, PartialOrd, Ord, PartialEq, Eq)]
pub(super) struct Way {
    pub(super) a: I,
    pub(super) b: I,
    pub(super) end: bool,
    pub(super) vital: bool,
}

#[derive(Clone, Copy)]
pub(super) struct Arc<const N: I> {
    pub(super) way: Way,
    pub(super) y: [u16; N],
}

#[derive(Clone)]
pub(super) struct Pulse<const N: I> {
    pub(super) n: I,
    pub(super) e: Vec<Arc<N>>,
}

impl Way {
    pub(super) fn src(self, k: I) -> I {
        2 * self.a + k / 2
    }
    pub(super) fn dst(self, k: I) -> I {
        2 * self.b + if self.end { 0 } else { (k + 1) / 2 }
    }
}

impl<const N: I> Pulse<N> {
    pub(super) fn test(&self, m: &mut Vec<Block>, mut outcome: impl FnMut(I, Block)) {
        let read = |r: &Arc<N>| {
            let mut z = m[r.y[0] as I];
            for i in 1..N {
                for k in 0..3 {
                    z[k] = z[k] & m[r.y[i] as I][k];
                }
            }
            if r.way.end {
                z[PRE] = Set::ZERO;
            }
            z
        };
        let mut f = vec![Set::ZERO; 2 * self.n];
        let mut b = f.clone();
        let mut e = Vec::with_capacity(self.e.len());

        for chunk in self.e.chunk_by(|a, b| a.way == b.way) {
            let c = chunk[0].way;
            let mut total = Block::default();
            for r in chunk {
                let z = read(r);
                for k in 0..3 {
                    total[k] = total[k] | z[k];
                }
            }
            for (k, w) in total.into_iter().enumerate() {
                if w.any() {
                    let (x, y) = (c.src(k), c.dst(k));
                    if k == EQ && c.vital {
                        f[y] = f[y] | w;
                        b[x] = b[x] | w;
                    } else {
                        e.push(Edge { a: x, b: y, w });
                    }
                }
            }
        }
        flood(&mut f, &mut b, &e);
        let mut v = vec![Block::default(); m.len()];
        for (i, r) in self.e.iter().enumerate() {
            let mut z = read(r);
            for k in 0..3 {
                z[k] = z[k] & f[r.way.src(k)] & b[r.way.dst(k)];
            }
            outcome(i, z);
            if (z[0] | z[1] | z[2]).any() {
                for &y in &r.y {
                    let a = &mut v[y as I];
                    for k in 0..3 {
                        a[k] = a[k] | z[k];
                    }
                }
            }
        }
        *m = v;
    }

    pub(super) fn states(&mut self) -> Vec<I> {
        let mut id = vec![0; self.n];
        for r in &self.e {
            id[r.way.a] = 1;
            id[r.way.b] = 1;
        }
        let old = index_kept(&mut id);
        for r in &mut self.e {
            r.way.a = id[r.way.a];
            r.way.b = id[r.way.b];
        }
        self.n = old.len();
        old
    }
}

pub(super) fn gap(x: I, y: I, k: I) -> I {
    (13 + 2 * y - 2 * x - k) % 12
}

pub(super) mod canonical_frame {
    use super::*;

    /// How a square is re-presented. New origin is at old corner i.
    /// New 0-axis points along old axis j. New frame obtained by g.
    #[derive(Clone, Copy, Debug)]
    pub struct Map {
        pub i: I,
        pub j: I,
        pub g: G,
    }

    impl Map {
        pub fn old(self, k: I) -> I {
            self.i ^ swap(k, self.j)
        }

        pub fn then(self, f: Map) -> Map {
            Map { i: self.old(f.i), j: self.j ^ f.j, g: f.g.mul(self.g) }
        }

        pub fn inv(self) -> Map {
            Map { i: swap(self.i, self.j), j: self.j, g: self.g.inv() }
        }
    }

    fn swap(i: I, j: I) -> I {
        if j == 1 && (i == 1 || i == 2) { 3 - i } else { i }
    }

    #[derive(Clone, Copy, PartialOrd, Ord, PartialEq, Eq, Hash, Debug)]
    struct Key {
        d: I,
        c: [Option<(I, G, I, I)>; 4],
    }

    pub struct Index {
        min: [Vec<(I, Vec<G>)>; 4],
        norm: [Vec<G>; 4],
        seen: HashMap<Key, (I, Map)>,
    }

    impl Index {
        pub fn new() -> Self {
            // min[t][p]: minimal pipe (t sorted after pipe idx) and
            // stabilizer elements taking p to it
            let min = from_fn(|t| {
                vec_n(ty(t).p.len(), |p| {
                    let sym = ty(t).sym.iter().copied();
                    let q = sym.clone().map(|g| g.p(t, p)).min().unwrap();
                    (q * 4 + t, sym.filter(|g| g.p(t, p) == q).collect())
                })
            });
            // norm[t][h]: canonicalize corner frame h by renaming
            let norm =
                from_fn(|t| vec_n(book().inv.len(), |i| book().minimize_frame(t, G(i), |f| f).0));
            Self { min, norm, seen: HashMap::new() }
        }

        fn key(&self, s: &Square) -> (Key, Map) {
            let mut low = I::MAX;
            s.each(|_, x, _| {
                for p in x.p {
                    low = low.min(self.min[x.t][p].0);
                }
            });
            let mut best = None;
            s.each(|i, x, d| {
                for j in [0, 1] {
                    let (q, ways) = &self.min[x.t][x.p[j]];
                    if *q != low {
                        continue;
                    }
                    for &a in ways {
                        let g = a.mul(x.g.inv());
                        let m = Map { i, j, g };
                        let key = Key {
                            d: g.gap(if j == 0 { d } else { neg(d) }),
                            c: from_fn(|k| {
                                s.c[m.old(k)].map(|y| {
                                    let t = y.t;
                                    let h = g.mul(y.g);
                                    let f = self.norm[t][h.0];
                                    (t, h.mul(f.inv()), f.p(t, y.p[j]), f.p(t, y.p[1 - j]))
                                })
                            }),
                        };
                        if best.is_none_or(|(old, _)| key < old) {
                            best = Some((key, m));
                        }
                    }
                }
            });
            best.unwrap()
        }

        pub fn lookup(&self, s: &Square) -> Option<(I, Map)> {
            let (k, m) = self.key(s);
            let &(i, n) = self.seen.get(&k)?;
            Some((i, m.then(n.inv())))
        }

        /// Returns true if new.
        pub fn insert(&mut self, s: &Square, i: I) -> bool {
            let (k, m) = self.key(s);
            use std::collections::hash_map::Entry::Vacant;
            if let Vacant(entry) = self.seen.entry(k) {
                entry.insert((i, m));
                true
            } else {
                false
            }
        }
    }
}

/// Find an obstruction to a palette crossing using the live triples on each pipe.
pub(super) mod palette_obstruction {
    use super::*;

    pub struct Low([Vec<u64>; 4]);

    impl Low {
        pub fn new() -> Self {
            Self(from_fn(|t| {
                ty(t)
                    .p
                    .iter()
                    .map(|&p| {
                        (0usize..64)
                            .filter(|&c| c.count_ones() == 3 && low(p, c))
                            .fold(0, |a, c| a | (1 << c))
                    })
                    .collect()
            }))
        }

        pub fn violation(&self, s: &Square) -> Option<(I, Color)> {
            let mut bad = None;
            s.each(|i, c, d| {
                let [a, b] = c.p.map(|p| self.0[c.t][p]);
                let win = a & b.reverse_bits();
                let other =
                    s.c[i ^ 3].is_some_and(|w| w.t < T && w.p.iter().all(|&p| pipe(w.t, p).on()));
                if win != 0 && d % 6 != 0 && !(c.t < T && other) {
                    bad = Some((i, win.trailing_zeros() as I));
                }
            });
            bad
        }
    }
}

/// Choose one canonical frame from each orbit of admissible squares.
pub(super) fn representatives() -> Vec<I> {
    let low = palette_obstruction::Low::new();
    let mut idx = canonical_frame::Index::new();
    book()
        .sq
        .iter()
        .enumerate()
        .filter_map(|(i, s)| (low.violation(s).is_none() && idx.insert(s, i)).then_some(i))
        .collect()
}
