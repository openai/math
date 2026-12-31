type Color = usize;
const D: I = 0;
const P: I = 1;
const T: I = 2;
const S: I = 3;
const PAL: [Color; 4] = [15, 31, 7, 15];
fn neg(d: I) -> I { (12 - d) % 12 }
fn opp(d: I) -> I { (d + 6) % 12 }

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash, Default)]
struct G(I);
const ID: G = G(0);

#[derive(Clone, Copy, Debug)]
struct Pipe {
   l: Color,
   r: Color,
   near: Color,
   hot: I,
   t: I,
   g: G,
   back: I,
   id: I,
   spent: u64,
}
impl Pipe {
   fn on(self) -> bool { self.t < 4 }
   fn pal(self) -> Color { self.g.color(PAL[self.t]) }
}
struct Ty {
   p: Vec<Pipe>,
   sym: Vec<G>,
   perm: Vec<Vec<I>>,
}
#[derive(Clone, Copy)]
struct Corner {
   t: I,
   g: G,
   p: [I; 2],
}
struct Square {
   c: [Option<Corner>; 4],
   d: I,
}
#[derive(Clone, Copy, Debug)]
struct Side {
   t: I,
   g: G,
   p: I,
}
type Spine = [Side; 2];
struct Book {
   color: Vec<[Color; 64]>,
   mul: Vec<Vec<G>>,
   inv: Vec<G>,
   ty: [Ty; 4],
   sp: Vec<Spine>,
   sq: Vec<Square>,
}
static BOOK: OnceLock<Book> = OnceLock::new();
fn book() -> &'static Book { BOOK.get().unwrap() }
fn ty(t: I) -> &'static Ty { &book().ty[t] }
fn pipe(t: I, p: I) -> Pipe { ty(t).p[p] }
impl G {
   fn mul(self, b: G) -> G { book().mul[self.0][b.0] }
   fn inv(self) -> G { book().inv[self.0] }
   fn color(self, x: Color) -> Color { book().color[self.0][x] }

   fn rev(self) -> bool { self.0 % 2 == 1 }
   fn gap(self, d: I) -> I {
      if self.rev() {
         neg(d)
      } else {
         d
      }
   }
   fn p(self, t: I, p: I) -> I { ty(t).perm[self.0][p] }
}
impl Square {
   fn corner(&self, i: I) -> Corner { self.c[i].unwrap() }
   fn gap(&self, i: I) -> I {
      if i == 0 || i == 3 {
         self.d
      } else {
         opp(self.d)
      }
   }
   fn each(&self, mut f: impl FnMut(I, Corner, I)) {
      for (i, c) in self.c.iter().enumerate() { if let Some(c) = *c { f(i, c, self.gap(i)); } }
   }
}
fn open() {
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
         let (g, back, id, spent) =
            if t == 4 { (ID, 0, I::MAX, 0) } else { (G(n()), n(), n(), u64::try_from(n()).unwrap()) };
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
   let mut sq = vec![];
   loop {
      let d = n();
      if d == 12 { break; }
      sq.push(Square {
         d,
         c: from_fn(|_| {
            let t = n();
            (t != 4).then(|| Corner { t, g: G(n()), p: [n(), n()] })
         }),
      });
   }
   assert!(BOOK.set(Book { color, mul, inv, ty, sp, sq }).is_ok());
}

fn rep(s: &Square) -> Vec<I> {
   let mut best = vec![I::MAX];
   s.each(|i, c, d| {
      for &g in &ty(c.t).sym {
         for j in [0, 1] {
            let mut v = vec![g.gap(if j == 0 { d } else { neg(d) })];
            for u in [i, i ^ (1 << j), i ^ (2 >> j), i ^ 3] {
               if let Some(x) = s.c[u] {
                  // normalized transform h maps x basis to new colors
                  let h = g.mul(c.g.inv()).mul(x.g);
                  // further canonicalize x standard via basis stab
                  let r = *ty(x.t).sym.iter().min_by_key(|&&r| h.mul(r.inv())).unwrap();
                  v.extend([x.t, h.mul(r.inv()).0, r.p(x.t, x.p[j]), r.p(x.t, x.p[1 - j])]);
               } else {
                  v.push(4);
               }
            }
            if v < best { best = v; }
         }
      }
   });
   best
}

type Line = [Mask; 12];
type Table = Vec<Line>;

fn pc(a: &mut Table) {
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

struct Source {
   sel: Vec<I>,
   pair: [Table; 4],
}
impl Source {
   fn project(sel: Vec<I>) -> Self {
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

   fn trim(mut self) -> Self {
      self.sel.retain(|&i| {
         let mut live = true;
         book().sq[i].each(|_, Corner { t, p: [p, q], .. }, d| live &= self.pair[t][p][d].get(q));
         live
      });
      Source::project(self.sel)
   }

   fn paths(mut self) -> Self {
      loop {
         let n = self.sel.len();
         for a in &mut self.pair { pc(a); }
         self = self.trim();
         if self.sel.len() == n { return self; }
      }
   }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct Ray {
   d: I,
   q: [I; 2],
}
impl Ray {
   fn gap(self, r: I) -> I {
      if r == 0 {
         self.d
      } else {
         opp(self.d)
      }
   }
}
impl Square {
   fn bar(&self, i: I, j: I, mut f: impl FnMut(I, I, [G; 2], Ray)) {
      // axis j active at i. try all orientations to Spine
      let x = self.corner(i);
      let y = self.corner(i ^ (1 << j));
      let id = pipe(x.t, x.p[j]).id;
      let d = self.gap(i);
      let a = book().sp[id];
      for r in [0, 1] {
         if a[r].t != x.t { continue; }
         for &g in &ty(x.t).sym {
            if g.p(x.t, x.p[j]) != a[r].p { continue; }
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
   fn bars(&self, mut f: impl FnMut(I, I)) {
      self.each(|i, x, _| {
         for j in [0, 1] { if (i >> j) & 1 == 0 && pipe(x.t, x.p[j]).on() { f(i, j); } }
      });
   }
}
impl Source {
   fn rays(&self) -> Vec<Vec<Ray>> {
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

fn low(a: Pipe, c: Color) -> bool {
   match a.t {
      T => a.pal() == c,
      S => a.pal() & c == c && a.g.color(3) & !c != 0,
      _ => false,
   }
}
fn admitted(s: &Square) -> bool {
   let mut yes = true;
   s.each(|u, c, d| {
      if d % 6 != 0 && c.p.iter().all(|&p| pipe(c.t, p).on()) {
         let [a, b] = c.p.map(|p| pipe(c.t, p));
         if (0usize..64).any(|x| x.count_ones() == 3 && low(a, x) && low(b, x ^ 63)) {
            yes &=
               c.t < T && s.c[u ^ 3].is_some_and(|w| w.t < T && w.p.iter().all(|&p| pipe(w.t, p).on()));
         }
      }
   });
   yes
}
fn tables() -> Source {
   let mut seen = std::collections::HashSet::new();
   let reps =
      par(&mut book().sq.iter().collect::<Vec<_>>(), || (), |_, _, &mut s| admitted(s).then(|| rep(s)));
   Source::project(
      reps.into_iter().enumerate().filter_map(|(i, r)| seen.insert(r?).then_some(i)).collect(),
   )
   .paths()
}
