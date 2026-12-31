//! Rays, ports and rotations used to compare adjacent squares.

use super::*;

#[derive(Clone)]
pub(super) struct Dyads {
    // matrix, index0 dead
    pub(super) ps: Vec<I>,
    pub(super) ord: Vec<I>,
    pub(super) mat: Vec<u16>,
}

impl Dyads {
    pub(super) fn new(t: I, m: &Mask) -> Self {
        let mut ord = vec![0; ty(t).p.len()];
        let mut ps = vec![];
        for p in m.iter() {
            ps.push(p);
            ord[p] = ps.len();
        }
        Dyads { mat: vec![0; (ps.len() + 1).pow(2)], ps, ord }
    }
    pub(super) fn blank(&self) -> Self {
        let mut b = self.clone();
        b.mat.fill(0);
        b
    }
    #[inline]
    pub(super) fn at(&self, p: I, q: I) -> I {
        self.ord[p] * (self.ps.len() + 1) + self.ord[q]
    }
    pub(super) fn gaps(&self, p: I, q: I) -> u16 {
        self.mat[self.at(p, q)]
    }
    pub(super) fn get(&self, p: I, d: I, q: I) -> bool {
        self.gaps(p, q) >> d & 1 != 0
    }
    pub(super) fn add(&mut self, p: I, d: I, q: I) {
        let k = self.at(p, q);
        self.mat[k] |= 1 << d;
    }
    pub(super) fn each(&self, mut f: impl FnMut(I, I, u16)) {
        for &p in &self.ps {
            let k = self.ord[p] * (self.ps.len() + 1) + 1;
            for (&q, &mask) in self.ps.iter().zip(&self.mat[k..]) {
                if mask != 0 {
                    f(p, q, mask);
                }
            }
        }
    }

    pub(super) fn clean(&mut self, t: I) {
        let m: Mask = self.ps.iter().copied().filter(|&p| self.get(p, 0, p)).collect();
        let mut b = Dyads::new(t, &m);
        for &p in &b.ps {
            for &q in &b.ps {
                let k = b.at(p, q);
                b.mat[k] = self.gaps(p, q);
            }
        }
        *self = b;
    }
}

pub(super) fn roll(a: u16, d: I) -> u16 {
    ((a << d) | (a >> (12 - d))) & 4095
}

pub(super) fn sumset(d: I, mut a: u16) -> u16 {
    if d & 1 != 0 {
        let v = a & 0xaaa;
        a |= roll(v, 1) | roll(v, 11);
    }
    roll(a, d)
}

#[derive(Clone, Copy, PartialOrd, Ord, PartialEq, Eq, Hash, Debug)]
pub(super) struct Port {
    pub(super) i: I, // Voice
    pub(super) g: G,
}

impl Port {
    pub(super) fn compose(self, g: G) -> Self {
        Self { i: self.i, g: self.g.mul(g) }
    }
    pub(super) fn pivot(self, z: Side) -> I {
        self.g.p(z.t, z.p)
    }
}

impl Ray {
    pub(super) fn slot(self) -> I {
        ((self.d + 1) / 2) % 6
    }
    pub(super) fn end(self) -> bool {
        self.d % 2 == 0
    }
    pub(super) fn permits(self, z: Ray, k: I) -> bool {
        match (self.end(), z.end()) {
            (true, true) => k == EQ,
            (true, false) => k == POST,
            (false, true) => k == PRE,
            _ => true,
        }
    }
    pub(super) fn diff(self, z: Ray, k: I) -> I {
        gap(self.slot(), z.slot(), k)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(super) struct Zone {
    pub(super) layer: I,
    pub(super) slot: I,
}

impl Zone {
    pub(super) fn end(self, n: I) -> bool {
        self.layer == n - 1
    }
    pub(super) fn next(self, n: I) -> Zone {
        Zone { layer: ((self.layer + 1) & !1) % n, slot: (self.slot + self.end(n) as I) % 6 }
    }
    pub(super) fn start(self) -> Zone {
        Zone { layer: self.layer & !1, ..self }
    }
    pub(super) fn index(self) -> I {
        6 * self.layer + self.slot
    }
}

impl Zone {
    pub(super) fn cmp_phase(self, z: Zone) -> I {
        if self.layer < z.layer {
            PRE
        } else if z.layer < self.layer {
            POST
        } else {
            EQ
        }
    }
    pub(super) fn gap(self, z: Zone) -> I {
        gap(self.slot, z.slot, self.cmp_phase(z))
    }
    pub(super) fn orders(self, z: Zone) -> std::ops::RangeInclusive<I> {
        if self.layer == z.layer && self.layer % 2 == 0 {
            PRE..=POST
        } else {
            let k = self.cmp_phase(z);
            k..=k
        }
    }
}

impl Square {
    pub(super) fn layers(&self) -> I {
        if self.d % 2 == 0 { 2 } else { 4 }
    }
    pub(super) fn axis(&self, i: I, j: I) -> Zone {
        let slot = if i >> j & 1 == 0 { 0 } else { 3 };
        if j == 0 {
            Zone { layer: self.layers() - 1, slot }
        } else {
            Zone { layer: 1, slot: (slot + self.d.div_ceil(2)) % 6 }
        }
    }
}
