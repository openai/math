//! Cycle/beam enumeration and feedback.

use super::*;
mod diagonal;

#[derive(Clone, Copy)]
pub struct Limits {
    pub beam: bool,
    pub diagonal: bool,
    pub ac: u8,
    pub hearing: bool,
    pub cap: I,
}

/// Surviving cyclic port pairs; in hearing mode, union shot mask.
pub struct Votes {
    pub full: bool, // beam or diagonal mode ran to completion
    pub bar: [BTreeMap<[I; 2], Bits>; 4],
}

#[derive(Default)]
pub struct Losses {
    pub one: [Vec<u32>; 4],
    pub two: [Vec<[u32; 2]>; 4],
}
dump_impl!(Losses, one, two);

fn pairs(g: &Grid, i: I) -> Vec<[I; 2]> {
    g.bar[i].iter().filter(|(_, d)| d.fail.is_none()).map(|(&k, _)| k).collect()
}

pub struct Paths {
    list: [Vec<Vec<I>>; 4],
    n: [I; 4],
}

impl Paths {
    pub fn new(g: &Grid) -> Self {
        let list: [_; 4] = from_fn(|i| {
            let mut v = vec![vec![]; g.d.dom[C[i]].len()];
            for [x, y] in pairs(g, i) {
                v[x].push(y);
            }
            v
        });
        let n = from_fn(|i| list[i].iter().flatten().map(|&y| list[succ(i)][y].len()).sum());
        Self { list, n }
    }

    pub fn split(&self) -> I {
        // cheaper diagonal
        let i = (self.n[0] + self.n[2] > self.n[1] + self.n[3]) as I;
        if self.n[i] <= self.n[i + 2] { i } else { i + 2 }
    }

    pub fn cycles(&self, cap: I) -> Option<Vec<Beam>> {
        let i = self.split();
        let k = i ^ 2;
        if self.n[i] + self.n[k] > cap.saturating_mul(10) {
            return None;
        }

        let mut via = HashMap::<_, Vec<I>>::new();
        for (x, l) in self.list[i].iter().enumerate() {
            for &y in l {
                for &z in &self.list[succ(i)][y] {
                    via.entry((z, x)).or_default().push(y);
                }
            }
        }
        let mut out = vec![];
        for (z, l) in self.list[k].iter().enumerate() {
            for &w in l {
                for &x in &self.list[succ(k)][w] {
                    let Some(ys) = via.get(&(z, x)) else {
                        continue;
                    };
                    if ys.len() > cap - out.len() {
                        return None;
                    }
                    for &y in ys {
                        let mut b = [0; 4];
                        for (j, p) in [x, y, z, w].into_iter().enumerate() {
                            b[C[(i + j) % 4]] = p;
                        }
                        out.push(b);
                    }
                }
            }
        }
        Some(out)
    }
}

impl Votes {
    fn beams(g: &Grid, s: &mut Stats, cfg: Limits) -> Option<Self> {
        if cfg.diagonal {
            return diagonal::solve(g, s, cfg);
        }

        let mut v = Votes { full: true, bar: Default::default() };
        let mut m = Bits::new(g.w.xs.len());

        // Check budget before doing any AC
        let mut quota = cfg.cap.saturating_mul(100);
        let cycles = Paths::new(g).cycles(cfg.cap)?;
        let mut bs = vec![];
        let n = cycles.len();
        for b in cycles {
            g.intersection(b, &mut m);
            if g.fail(b, &m).is_some() {
                continue;
            }
            if cfg.ac != 0 {
                quota = quota.checked_sub(m.count())?;
            }
            bs.push(b);
        }

        s.inc(4, n);
        for b in bs {
            g.intersection(b, &mut m);
            s.inc(5, 1);
            s.inc(6, m.count());
            if cfg.ac != 0 {
                let fail = arc_consistency::prune(cfg.ac, g, b, &mut m, |_, _, loss| match loss {
                    arc_consistency::Loss::Exit(_, _) => s.inc(7, 1),
                    arc_consistency::Loss::Need(_) => s.inc(9, 1),
                });
                if fail.is_some() {
                    continue;
                }
            }
            s.inc(10, 1);
            s.inc(11, m.count());
            for i in 0..4 {
                let e = v.bar[i].entry(ends(i).map(|u| b[u]));
                if cfg.hearing {
                    e.or_insert_with(|| Bits::new(g.w.xs.len())).or(&m);
                } else {
                    e.or_default();
                }
            }
        }
        Some(v)
    }

    pub fn solve(g: &Grid, s: &mut Stats, cfg: Limits) -> Self {
        s.inc(0, 1);
        s.inc(1, g.w.xs.len());
        for bar in &g.bar {
            s.inc(2, bar.len());
            s.inc(3, bar.values().filter(|d| d.fail.is_none()).count());
        }

        if cfg.beam {
            if let Some(v) = Self::beams(g, s, cfg) {
                return v;
            }
            s.inc(12, 1);
        }
        Votes {
            full: false,
            bar: from_fn(|i| pairs(g, i).into_iter().map(|k| (k, Bits::default())).collect()),
        }
    }

    pub fn apply(&self, d: &Data, q: &mut QScene, s: &mut Stats) -> Losses {
        let mut losses = Losses::default();

        for i in 0..4 {
            for r in 0..2 {
                let u = ends(i)[r];
                let mut ok = vec![false; q.dom[u].len()];
                for k in self.bar[i].keys() {
                    ok[k[r]] = true;
                }
                for (j, b) in ok.into_iter().enumerate() {
                    if !b && q.ok[u][j] {
                        losses.one[u].push(small(j));
                        s.inc(13, 1);
                        q.ok[u][j] = false;
                    }
                }
            }
        }

        for (a, t) in q.arc.iter_mut().zip(&d.rows) {
            a.j.retain(|&(p, _)| {
                if !(0..2).all(|r| q.ok[a.u[r]][p[r]]) {
                    return false;
                }
                let k = swap(p, t.swap);
                if self.bar[t.i].contains_key(&k) {
                    true
                } else {
                    losses.two[t.i].push(k.map(small));
                    false
                }
            });
        }
        for v in &mut losses.two {
            unique(v);
            s.inc(14, v.len());
        }
        losses
    }
}
