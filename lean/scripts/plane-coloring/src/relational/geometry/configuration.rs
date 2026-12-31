//! The actions of color and direction permutations on local configurations.

use super::*;

pub(super) type Color = usize;

pub(super) const D: I = 0;

pub(super) const P: I = 1;

pub(super) const T: I = 2;

pub(super) const S: I = 3;

pub(super) const PAL: [Color; 4] = [15, 31, 7, 15];

pub(super) fn neg(d: I) -> I {
    (12 - d) % 12
}

pub(super) fn opp(d: I) -> I {
    (d + 6) % 12
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash, Default)]
pub(super) struct G(pub(super) I);

pub(super) const ID: G = G(0);

#[derive(Clone, Copy, Debug)]
pub(super) struct Pipe {
    pub(super) l: Color,
    pub(super) r: Color,
    pub(super) near: Color,
    pub(super) hot: I,
    pub(super) t: I,
    pub(super) g: G,
    pub(super) back: I,
    pub(super) id: I,
    pub(super) spent: u64,
}

impl Pipe {
    pub(super) fn on(self) -> bool {
        self.t < 4
    }
    pub(super) fn pal(self) -> Color {
        self.g.color(PAL[self.t])
    }
}

pub(super) struct Ty {
    pub(super) p: Vec<Pipe>,
    pub(super) sym: Vec<G>,
    pub(super) perm: Vec<Vec<I>>,
}

#[derive(Clone, Copy)]
pub(super) struct Corner {
    pub(super) t: I,
    pub(super) g: G,
    pub(super) p: [I; 2],
}

pub(super) struct Square {
    pub(super) c: [Option<Corner>; 4],
    pub(super) d: I,
}

#[derive(Clone, Copy, Debug)]
pub(super) struct Side {
    pub(super) t: I,
    pub(super) g: G,
    pub(super) p: I,
}

pub(super) type Spine = [Side; 2];

pub(super) struct Book {
    pub(super) color: Vec<[Color; 64]>,
    pub(super) mul: Vec<Vec<G>>,
    pub(super) inv: Vec<G>,
    pub(super) ty: [Ty; 4],
    pub(super) sp: Vec<Spine>,
    pub(super) sq: Vec<Square>,
    pub(super) tickets: Vec<[I; 6]>,
}

impl Book {
    /// Return a stabilizer element h minimizing the frame g h⁻¹, and that frame.
    pub(super) fn minimize_frame<K: Ord>(&self, t: I, g: G, key: impl Fn(G) -> K) -> (G, G) {
        self.ty[t]
            .sym
            .iter()
            .map(|&h| (h, self.mul[g.0][self.inv[h.0].0]))
            .min_by_key(|&(_, f)| key(f))
            .expect("empty stabilizer")
    }

    /// Expand a ticket as in Pipes.Ticket.square.
    pub(super) fn ticket_square(&self, [d, sp, a, b, c, e]: [I; 6]) -> Square {
        let mut s = Square { d, c: [None; 4] };
        if sp < self.sp.len() {
            for r in [0, 1] {
                let side = self.sp[sp][r];
                let pipe2 = [a, b][r] % 1024;
                s.c[r] = Some(Corner { t: side.t, g: side.g, p: [side.p, pipe2] });
                let v = self.ty[side.t].p[pipe2];
                if v.on() {
                    s.c[r + 2] = Some(Corner {
                        t: v.t,
                        g: self.mul[side.g.0][v.g.0],
                        p: [[c, e][r] % 1024, v.back],
                    });
                }
            }
        } else {
            s.c[0] = Some(Corner { t: a / 1024, g: ID, p: [a % 1024, b % 1024] });
        }
        s
    }

    /// The atlas uses the least frame at the opposite corner, ordered first
    /// by orientation and then by permutation. Rename both pipes accordingly.
    fn atlas_square(&self, row: [I; 6]) -> Square {
        let mut s = self.ticket_square(row);
        if let Some(c) = &mut s.c[3] {
            let (h, g) = self.minimize_frame(c.t, c.g, |f| (f.0 % 2, f.0 / 2));
            c.g = g;
            c.p = c.p.map(|p| self.ty[c.t].perm[h.0][p]);
        }
        s
    }
}

pub(super) static BOOK: OnceLock<Book> = OnceLock::new();

pub(super) fn book() -> &'static Book {
    BOOK.get().unwrap()
}

pub(super) fn ty(t: I) -> &'static Ty {
    &book().ty[t]
}

pub(super) fn pipe(t: I, p: I) -> Pipe {
    ty(t).p[p]
}

impl G {
    pub(super) fn mul(self, b: G) -> G {
        book().mul[self.0][b.0]
    }
    pub(super) fn inv(self) -> G {
        book().inv[self.0]
    }
    pub(super) fn color(self, x: Color) -> Color {
        book().color[self.0][x]
    }

    pub(super) fn rev(self) -> bool {
        self.0 % 2 == 1
    }
    pub(super) fn gap(self, d: I) -> I {
        if self.rev() { neg(d) } else { d }
    }
    pub(super) fn p(self, t: I, p: I) -> I {
        ty(t).perm[self.0][p]
    }
}

impl Square {
    pub(super) fn corner(&self, i: I) -> Corner {
        self.c[i].unwrap()
    }
    pub(super) fn gap(&self, i: I) -> I {
        if i == 0 || i == 3 { self.d } else { opp(self.d) }
    }
    pub(super) fn each(&self, mut f: impl FnMut(I, Corner, I)) {
        for (i, c) in self.c.iter().enumerate() {
            if let Some(c) = *c {
                f(i, c, self.gap(i));
            }
        }
    }
}

pub(super) fn open() {
    let a = std::fs::read_to_string("book").unwrap();
    let mut i = a.split_whitespace();
    let mut n = || -> I { i.next().unwrap().parse().unwrap() };
    let k = 1440;
    let color = vec_n(k, |_| from_fn(|_| n()));
    let key = |a: &[Color; 64], b: &[Color; 64]| -> [Color; 6] { from_fn(|j| a[b[1 << j]]) };
    let table: HashMap<_, _> = (0..k).step_by(2).map(|j| (key(&color[j], &color[0]), j)).collect();
    let mul = vec_n(k, |x| vec_n(k, |y| G(table[&key(&color[x], &color[y])] + (x + y) % 2)));
    let inv = mul.iter().map(|r| G(r.iter().position(|&x| x == ID).unwrap())).collect();
    let ty: [Ty; 4] = from_fn(|_| {
        let (m, h) = (n(), n());
        assert!(m <= 768);
        let p = vec_n(m, |_| {
            let (l, r, near, hot, t) = (n(), n(), n(), n(), n());
            let (g, back, id, spent) = if t == 4 {
                (ID, 0, I::MAX, 0)
            } else {
                (G(n()), n(), n(), u64::try_from(n()).unwrap())
            };
            Pipe { l, r, near, hot, t, g, back, id, spent }
        });

        let mut perm = vec![vec![]; k];
        let sym = vec_n(h, |_| {
            let j = n();
            perm[j] = vec_n(m, |_| n());
            G(j)
        });
        Ty { p, sym, perm }
    });
    let sp = vec_n(n(), |_| {
        let t = n();
        let p = n();
        let r = ty[t].p[p];
        [Side { t, p, g: ID }, Side { t: r.t, p: r.back, g: r.g }]
    });
    let tickets = vec_n(n(), |_| from_fn(|_| n()));
    assert!(i.next().is_none(), "trailing ticket data");
    let mut b = Book { color, mul, inv, ty, sp, tickets, sq: vec![] };
    b.sq = b.tickets.iter().map(|&row| b.atlas_square(row)).collect();
    assert!(BOOK.set(b).is_ok());
}

pub(super) type Line = [Mask; 12];

pub(super) type Table = Vec<Line>;

pub(super) fn pc(a: &mut Table) {
    // require extension angles with same phase as q, p
    for p in 0..a.len() {
        for d in 0..12 {
            for q in a[p][d].clone().iter() {
                let ok = (0..12).all(|e| a[p][e].meets(&a[q][(e + 12 - d) % 12]));
                if !ok {
                    a[p][d].del(q);
                    a[q][neg(d)].del(p);
                }
            }
        }
    }
}

pub(super) struct Source {
    pub(super) sel: Vec<I>,
    pub(super) pair: [Table; 4],
}

impl Source {
    pub(super) fn project(sel: Vec<I>) -> Self {
        let mut pair = from_fn(|t| vec![Line::default(); ty(t).p.len()]);
        for &i in &sel {
            book().sq[i].each(|_, Corner { t, p: [p, q], .. }, d| {
                for &g in &ty(t).sym {
                    let (p, q, d) = (g.p(t, p), g.p(t, q), g.gap(d));
                    pair[t][p][d].add(q);
                    pair[t][q][neg(d)].add(p);
                }
            });
        }
        Source { sel, pair }
    }

    pub(super) fn trim(mut self) -> Self {
        self.sel.retain(|&i| {
            let mut live = true;
            book().sq[i]
                .each(|_, Corner { t, p: [p, q], .. }, d| live &= self.pair[t][p][d].get(q));
            live
        });
        Source::project(self.sel)
    }

    pub(super) fn paths(mut self) -> Self {
        loop {
            let n = self.sel.len();
            for a in &mut self.pair {
                pc(a);
            }
            self = self.trim();
            if self.sel.len() == n {
                return self;
            }
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) struct Ray {
    pub(super) d: I,
    pub(super) q: [I; 2],
}

impl Ray {
    pub(super) fn gap(self, r: I) -> I {
        if r == 0 { self.d } else { opp(self.d) }
    }
}

impl Square {
    pub(super) fn bar(&self, i: I, j: I, mut f: impl FnMut(I, I, [G; 2], Ray)) {
        // axis j active at i. try all orientations to Spine
        let x = self.corner(i);
        let y = self.corner(i ^ (1 << j));
        let id = pipe(x.t, x.p[j]).id;
        let d = self.gap(i);
        let a = book().sp[id];
        for r in [0, 1] {
            if a[r].t != x.t {
                continue;
            }
            for &g in &ty(x.t).sym {
                if g.p(x.t, x.p[j]) != a[r].p {
                    continue;
                }
                let h = a[1 - r].g.inv().mul(a[r].g).mul(g).mul(x.g.inv()).mul(y.g);
                let mut gg = [ID; 2];
                gg[r] = g;
                gg[1 - r] = h;
                let mut q = [0; 2];
                q[r] = g.p(x.t, x.p[1 - j]);
                q[1 - r] = h.p(y.t, y.p[1 - j]);
                let u = g.gap(if j == 0 { d } else { neg(d) });
                f(id, r, gg, Ray { q, d: if r == 0 { u } else { opp(u) } })
            }
        }
    }
    pub(super) fn bars(&self, mut f: impl FnMut(I, I)) {
        self.each(|i, x, _| {
            for j in [0, 1] {
                if (i >> j) & 1 == 0 && pipe(x.t, x.p[j]).on() {
                    f(i, j);
                }
            }
        });
    }
}

impl Source {
    pub(super) fn rays(&self) -> Vec<Vec<Ray>> {
        let mut v = vec![vec![]; book().sp.len()];
        for &s in &self.sel {
            let sq = &book().sq[s];
            sq.bars(|i, j| sq.bar(i, j, |id, _, _, ray| v[id].push(ray)));
        }

        for l in &mut v {
            l.sort();
            l.dedup();
        }
        v
    }
}

pub(super) fn low(a: Pipe, c: Color) -> bool {
    match a.t {
        T => a.pal() == c,
        S => a.pal() & c == c && a.g.color(3) & !c != 0,
        _ => false,
    }
}
