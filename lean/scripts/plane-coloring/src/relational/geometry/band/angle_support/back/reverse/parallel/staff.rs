//! Indexing arc and state geometry in a parallel stage.

use super::*;

#[derive(Clone, Copy)]
pub(super) struct Oriented {
    pub id: u32,
    pub offset: u8, // view slot in representative
}

impl Oriented {
    pub fn undo(self, j: usize) -> Self {
        Oriented { offset: (self.offset + (6 - j) as u8) % 6, ..self }
    }
}

pub(super) struct Candidates {
    /// [quiet_only][slot 0 pipe]
    pub pipe: [Vec<Vec<Oriented>>; 2],
    /// Indexed first by side in the view, then by state.
    pub end: [Vec<Vec<Oriented>>; 2],
    /// Six Tones, packed, by state.
    pub tones: Vec<usize>,
    pub quiet: Vec<bool>,
}

impl Candidates {
    fn build(t: usize) -> Self {
        let cat = crate::geometry::band::catalog();
        let w = cat.ways(t);
        let ps = ty(t).p.len();
        let tones = w
            .states
            .iter()
            .map(|state| state.iter().rev().fold(0, |x, &p| x * 16 + tone(t, p as usize, false)))
            .collect();
        let quiet: Vec<_> = (0..ps).map(|p| cat.quiet[t][p] == [short(p); 2]).collect();
        let mut pipe = from_fn(|_| vec![Vec::new(); ps]);
        let mut end = from_fn(|_| vec![Vec::new(); w.states.len()]);
        for (i, r) in w.recs.iter().enumerate() {
            let soft = r.tune.iter().all(|&p| quiet[p as usize]);
            for j in 0..6 {
                let p = r.tune[j] as usize;
                let o = Oriented { id: small(i), offset: j as u8 };
                pipe[0][p].push(o);
                if soft {
                    pipe[1][p].push(o);
                }
                for side in 0..2 {
                    end[side][w.rot[r.st[side] as usize][j] as usize].push(o);
                }
            }
        }
        Candidates { pipe, end, tones, quiet }
    }
}

pub(super) struct Shape {
    pub z: Z, // at slot 0
    pub seed: bool,
    pub notes: [usize; 6], // index of would-be note if slot's pipe is 0
    pub cell: [usize; 2],  // cell indices at keys, [src, dst]
}

pub(super) struct Staff<'a> {
    pub l: &'a Local<'a>,
    pub site: &'a Site<'a>,
    pub i: Ep,
    pub cat: &'static Ways,
    pub opts: &'static Candidates,
    pub cells: Vec<usize>, // packed Cells
    pub shapes: Vec<Shape>,
    qlen: usize,
    ps: usize,
}

impl<'a> Staff<'a> {
    pub fn new(l: &'a Local<'a>, i: Ep) -> Self {
        static OPTS: [OnceLock<Candidates>; 2] = [OnceLock::new(), OnceLock::new()];
        let site = &l.ends[i];
        let t = site.e.t;
        let cat = site.cat();
        let mut a = Staff {
            l,
            site,
            i,
            cat,
            cells: vec![],
            shapes: vec![],
            qlen: cat.states.len(),
            ps: ty(t).p.len(),
            opts: OPTS[t].get_or_init(|| Candidates::build(t)),
        };
        for z in 0..l.geo.nz() {
            for delta in 0..2 {
                let seed = delta == 0;
                let notes = from_fn(|slot| {
                    let j = site.step(slot);
                    a.index(Note { p: 0, z: l.geo.shift(z, j), d: delta + 2 * j })
                });
                let cell = from_fn(|side| {
                    let z = if seed && side == 0 { l.geo.shift(z, 1) } else { z };
                    let k = l.geo.cells(z, side == 1);
                    if let Some(i) = a.cells.iter().position(|&x| x == k) {
                        i
                    } else {
                        a.cells.push(k);
                        a.cells.len() - 1
                    }
                });
                a.shapes.push(Shape { z, seed, notes, cell });
            }
        }
        a
    }

    pub fn keys(&self) -> usize {
        self.qlen * self.cells.len()
    }
    pub fn notes(&self) -> usize {
        self.ps * self.l.geo.nz() * 12
    }

    pub fn split_key(&self, k: usize) -> (usize, usize) {
        (k / self.qlen, k % self.qlen)
    }

    pub fn encode_key(&self, k: usize) -> Bv {
        let (cell, q) = self.split_key(k);
        Bv::new(30, self.cells[cell] << 24 | self.opts.tones[q])
    }

    pub fn side(&self, side: usize) -> usize {
        side ^ self.site.e.rev as usize
    }

    /// For an endpoint's state, the index in the arc of slot read as first.
    pub fn head(&self, sh: &Shape, side: usize) -> usize {
        if sh.seed && side == 0 { self.site.step(1) } else { 0 }
    }

    pub fn key(&self, sh: &Shape, o: Oriented, side: usize) -> usize {
        let q = self.cat.recs[o.id as usize].st[self.side(side)] as usize;
        let j = (o.offset as usize + self.head(sh, side)) % 6;
        sh.cell[side] * self.qlen + self.cat.rot[q][j] as usize
    }

    pub fn index(&self, n: Note) -> usize {
        (n.z * 12 + n.d) * self.ps + n.p as usize
    }
    pub fn note(&self, idx: usize) -> Note {
        Note { p: short(idx % self.ps), z: idx / self.ps / 12, d: idx / self.ps % 12 }
    }

    pub fn pipe(&self, o: Oriented, j: usize) -> usize {
        self.cat.recs[o.id as usize].tune[(o.offset as usize + j) % 6] as usize
    }

    pub fn shape(&self, z: Z, odd: usize) -> &Shape {
        &self.shapes[2 * z + odd]
    }

    /// At some slot we want zone z and gap d. Find shape and that slot.
    pub fn slot(&self, z: Z, d: Gap) -> (&Shape, usize) {
        (self.shape(self.l.geo.shift(z, 6 - d / 2), d % 2), self.site.step(d / 2))
    }

    pub fn beat(&self, sh: &Shape, o: Oriented) -> Beat {
        let back = 6 - self.site.step(o.offset as usize);
        Beat { i: self.i, id: o.id, z: self.l.geo.shift(sh.z, back) }
    }

    pub fn compatible(&self, sh: &Shape, col: Col) -> bool {
        let d = (!sh.seed) as Gap;
        match col {
            None => self.l.geo.pin(sh.z) == d,
            Some(x) => self.l.geo.ok(self.l.z[x], d, sh.z),
        }
    }

    /// At node, slot incompatibility with anchor already in Book table.
    #[inline]
    pub fn incompatible(&self, sh: &Shape, col: Col, o: Oriented) -> bool {
        if !self.l.node() {
            return false;
        }
        let row = &source().pair[self.site.e.t][col.unwrap()];
        for j in 0..6 {
            let d = 2 * j + (!sh.seed) as usize;
            if !row[d].get(self.pipe(o, j)) {
                return true;
            }
        }
        false
    }

    /// Slot-pair blocker. Return pair of view indices in representative.
    pub fn clash(&self, id: u32) -> Option<(usize, usize)> {
        let pair = self.site.port.as_ref().unwrap().1;
        let t = self.cat.recs[id as usize].tune;
        for (j, &p) in t.iter().enumerate() {
            if !pair.get(p as usize, 0, p as usize) {
                return Some((j, j));
            }
        }
        for i in 0..6 {
            for j in i + 1..6 {
                if !pair.get(t[i] as usize, 2 * (j - i), t[j] as usize) {
                    return Some((i, j));
                }
            }
        }
        None
    }
}
