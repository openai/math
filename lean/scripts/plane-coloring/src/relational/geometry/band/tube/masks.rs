//! Mask computation on raw shots.

use super::*;

type Key = [I; 2];

#[derive(Clone, Copy)]
pub struct Shot {
    /// zone ID
    pub z: u8,
    /// corner pipes in atlas square corner frames
    pub p: [u16; 4],
}

pub struct Shots {
    pub sq: &'static Square,
    pub xs: Vec<Shot>,
    pub via: Vec<Vec<u32>>, // arc, shot → ray
    pub arc: [Vec<I>; 4],   // cyc → arcs
}

impl Shots {
    fn new(s: &Snap, d: &Data) -> Self {
        let sq = square::square(d.sq);
        let mut out = Self { sq, xs: vec![], via: vec![vec![]; d.rows.len()], arc: d.bars() };

        for k in 0..6 * sq.layers() {
            let [a, b, c, e] = from_fn(|i| choices(s, d, &out, i, zone(k)));
            for a in a.iter().flatten() {
                for b in &b[a.v] {
                    for c in &c[b.v] {
                        let Some(e) = e[c.v].iter().find(|e| e.v == a.u) else {
                            continue;
                        };
                        let mut p = [0; 4];
                        for (i, f) in [a, b, c, e].into_iter().enumerate() {
                            p[C[i]] = short(f.u);
                            for (&h, &y) in out.arc[i].iter().zip(&f.via) {
                                out.via[h].push(y);
                            }
                        }
                        out.xs.push(Shot { z: k as u8, p });
                    }
                }
            }
        }
        out
    }
}

struct Choice {
    u: I,
    v: I,
    via: Vec<u32>,
}

fn choices(s: &Snap, d: &Data, w: &Shots, i: I, z: Zone) -> Vec<Vec<Choice>> {
    // Which pipe pairs map to rays on every arc?
    let mut pairs = vec![];
    let mut index = HashMap::new();
    let [t, t1] = ends(i).map(|u| w.sq.corner(u).t);

    for (j, &h) in w.arc[i].iter().enumerate() {
        let a = d.arcs()[h];
        let r = d.rows[h].swap;
        let gap = a.g[0].gap(w.sq.axis(a.u[0], i & 1).gap(z));
        let f = a.g[r].inv();
        let g = a.g[r ^ 1].inv();

        for (k, &y) in s.lanes[&a.id].rays.iter().enumerate() {
            if y.d != gap {
                continue;
            }
            let u = f.p(t, y.q[r]);
            let v = g.p(t1, y.q[r ^ 1]);
            if j == 0 {
                index.insert((u, v), pairs.len());
                pairs.push(Choice { u, v, via: vec![small(k)] });
            } else if let Some(&p) = index.get(&(u, v)) {
                if pairs[p].via.len() == j {
                    pairs[p].via.push(small(k));
                }
            }
        }
    }
    let mut rows = vec_n(ty(t).p.len(), |_| vec![]);
    for f in pairs {
        if f.via.len() == w.arc[i].len() {
            rows[f.u].push(f);
        }
    }
    rows
}

// Bulk pull under shot→ray maps.

#[inline(never)]
fn transpose(b: &mut [u64; 64]) {
    #[inline(always)]
    fn stage<const K: I>(b: &mut [u64; 64]) {
        let n = 1 << K;
        let m = u64::MAX / (1 + (1 << n));
        for c in b.chunks_mut(n * 2) {
            let (a, b) = c.split_at_mut(n);
            for (x, y) in a.iter_mut().zip(b) {
                let t = ((*x >> n) ^ *y) & m;
                *x ^= t << n;
                *y ^= t;
            }
        }
    }
    stage::<0>(b);
    stage::<1>(b);
    stage::<2>(b);
    stage::<3>(b);
    stage::<4>(b);
    stage::<5>(b);
}

fn constrain(w: &Shots, mut out: Vec<&mut Bits>, maps: Vec<(I, Vec<&Bits>)>) {
    let mut v = vec![0; w.xs.len()];
    let mut y = vec![];
    let mut a = [0; 64];

    for (i, rows) in out.chunks_mut(64).enumerate() {
        v.fill(u64::MAX);
        for &(h, ref m) in &maps {
            y.clear();
            for j in 0..m[0].0.len() {
                for (x, r) in a.iter_mut().zip(&m[64 * i..]) {
                    *x = r.0[j];
                }
                transpose(&mut a);
                y.extend_from_slice(&a);
            }
            for (x, &k) in v.iter_mut().zip(&w.via[h]) {
                *x &= y[k as I];
            }
        }
        for (j, c) in v.chunks(64).enumerate() {
            a[..c.len()].copy_from_slice(c);
            transpose(&mut a);
            for (&x, r) in a.iter().zip(rows.iter_mut()) {
                r.0[j] &= x;
            }
        }
    }
}

// Coverage

type List = Vec<(I, u64)>;

fn add(v: &mut List, i: I) {
    if v.last().is_none_or(|t| t.0 != i / 64) {
        v.push((i / 64, 0));
    }
    v.last_mut().unwrap().1 |= 1 << (i % 64);
}

struct Targets(Vec<(Need, List)>);

impl Targets {
    fn new(mut v: Vec<(Need, List)>) -> Self {
        v.sort_by_key(|(_, l)| l.len());
        Self(v)
    }

    fn fail(&self, m: &Bits) -> Option<Need> {
        self.0.iter().find(|(_, l)| !l.iter().any(|&(i, x)| m.0[i] & x != 0)).map(|r| r.0)
    }
}

pub struct Solo {
    pub mask: Bits, // filter via H
    marks: Targets, // valid for subsets of mask
    pub fail: Option<Need>,
}

pub struct Duo {
    pub rows: Vec<I>, // J rows
    pub mask: Bits,   // via H,J
    pub fail: Option<Need>,
}

pub struct Grid<'a> {
    pub s: &'a Snap,
    pub d: &'a Data,
    pub w: Shots,
    cells: Targets,
    /// Feasible after pin check alone
    pub pin: Bits,
    pub corner: [Vec<Solo>; 4],
    /// entry iff passes both Solo and present in all J lists
    pub bar: [BTreeMap<Key, Duo>; 4],
}

fn solo(s: &Snap, d: &Data, w: &Shots, u: I, all: &Bits, cells: &Targets) -> Vec<Solo> {
    let mut masks = vec![all.clone(); d.dom[u].len()];
    constrain(
        w,
        masks.iter_mut().collect(),
        d.arcs()
            .iter()
            .enumerate()
            .filter_map(|(h, a)| {
                let r = a.u.iter().position(|&v| v == u)?;
                let l = &s.lanes[&a.id].h[r];
                Some((h, d.rows[h].h[r].iter().map(|&k| &l[&(k as I)].1).collect()))
            })
            .collect(),
    );

    let ty = ty(w.sq.corner(u).t);
    let mut via = vec![vec![]; ty.p.len()];
    for (i, x) in w.xs.iter().enumerate() {
        add(&mut via[x.p[u] as I], i);
    }

    let n = w.xs.len();
    masks
        .into_iter()
        .zip(&d.dom[u])
        .map(|(mask, p)| {
            let v = &s.vertices[&p.i];
            let mut b = vec![Bits::new(n); v.marks.len()];
            for (&q, l) in ty.perm[p.g.0].iter().zip(&via) {
                if l.is_empty() {
                    continue;
                }
                for j in bits(v.dot[q] as u64) {
                    for &(i, x) in l {
                        b[j].0[i] |= x & mask.0[i];
                    }
                }
            }
            let marks = Targets::new(
                b.into_iter()
                    .enumerate()
                    .map(|(j, b)| {
                        (
                            Need::Mark(u, j),
                            b.0.into_iter().enumerate().filter(|r| r.1 != 0).collect(),
                        )
                    })
                    .collect(),
            );
            let fail = cells.fail(&mask).or_else(|| marks.fail(&mask));
            Solo { mask, marks, fail }
        })
        .collect()
}

impl<'a> Grid<'a> {
    pub fn new(s: &'a Snap, d: &'a Data) -> Self {
        let w = Shots::new(s, d);
        let mut all = Bits::new(w.xs.len());
        let mut cells = vec_n(w.sq.layers() * 6, |k| (Need::Cell(k), vec![]));
        for (i, x) in w.xs.iter().enumerate() {
            all.add(i);
            add(&mut cells[x.z as I].1, i);
        }
        let cells = Targets::new(cells);
        let mut pin = all;
        if d.rows.iter().any(|r| r.pin.enabled()) {
            pin.filter(|i| pins::bad(s, d, &w, i).is_none());
        }
        let corner = from_fn(|u| solo(s, d, &w, u, &pin, &cells));
        let mut g = Self { s, d, w, cells, pin, corner, bar: Default::default() };
        g.bar = from_fn(|i| g.duo(i));
        g
    }

    fn duo(&self, i: I) -> BTreeMap<Key, Duo> {
        let mut m = BTreeMap::new();
        let arc = &self.w.arc[i];
        let [src, dst] = ends(i).map(|u| &self.corner[u]);
        for (k, &h) in arc.iter().enumerate() {
            for &(p, j) in &self.d.rows[h].j {
                let key @ [x, y] = p.map(|v| v as I);
                if k == 0 {
                    if src[x].fail.is_none() && dst[y].fail.is_none() {
                        let mut mask = src[x].mask.clone();
                        mask.cut(&dst[y].mask);
                        m.insert(key, Duo { rows: vec![j as I], mask, fail: None });
                    }
                } else if let Some(d) = m.get_mut(&key) {
                    d.rows.push(j as I);
                }
            }
            m.retain(|_, d| d.rows.len() == k + 1);
        }

        let maps = arc
            .iter()
            .enumerate()
            .map(|(k, &h)| {
                let l = &self.s.lanes[&self.d.arcs()[h].id].j;
                (h, m.values().map(|d| &l[&d.rows[k]].1).collect())
            })
            .collect();
        constrain(&self.w, m.values_mut().map(|d| &mut d.mask).collect(), maps);
        for (&[x, y], d) in &mut m {
            d.fail = self
                .cells
                .fail(&d.mask)
                .or_else(|| src[x].marks.fail(&d.mask))
                .or_else(|| dst[y].marks.fail(&d.mask));
        }
        m
    }

    pub fn intersection(&self, b: Beam, out: &mut Bits) {
        for i in 0..4 {
            let m = &self.bar[i][&ends(i).map(|u| b[u])].mask;
            if i == 0 {
                out.0.copy_from_slice(&m.0);
            } else {
                out.cut(m);
            }
        }
    }

    pub fn fail(&self, b: Beam, m: &Bits) -> Option<Need> {
        self.cells.fail(m).or_else(|| (0..4).find_map(|u| self.corner[u][b[u]].marks.fail(m)))
    }
}

impl Grid<'_> {
    /// Masks of assigned endpoints. Intersection is the allowed shots.
    /// Adjacent assigned endpoints must have a duo entry.
    pub fn masks(&self, b: &[Option<I>; 4]) -> [Option<&Bits>; 4] {
        let mut seen = [false; 4];
        let mut out = [None; 4];
        for i in 0..4 {
            let [u, v] = ends(i);
            if let (Some(x), Some(y)) = (b[u], b[v]) {
                out[u] = Some(&self.bar[i][&[x, y]].mask);
                seen[u] = true;
                seen[v] = true;
            }
        }
        for u in 0..4 {
            if !seen[u] {
                if let Some(x) = b[u] {
                    out[u] = Some(&self.corner[u][x].mask);
                }
            }
        }
        // Assigned endpoints already incorporate pin.
        if b.iter().all(Option::is_none) {
            out[0] = Some(&self.pin);
        }
        out
    }

    /// Shot mask and coverage check for any subset of endpoints assigned.
    pub fn partial(&self, b: &[Option<I>; 4], out: &mut Bits) -> Option<Need> {
        let mut ms = self.masks(b).into_iter().flatten();
        out.0.copy_from_slice(&ms.next().unwrap().0);
        for m in ms {
            out.cut(m);
        }
        self.cells.fail(out).or_else(|| (0..4).find_map(|u| self.corner[u][b[u]?].marks.fail(out)))
    }
}
