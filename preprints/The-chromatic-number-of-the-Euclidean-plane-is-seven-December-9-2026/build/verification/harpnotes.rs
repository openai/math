fn color_at(t: I, i: I) -> Color { 1 << (i % (4 + t)) }
fn wall(t: I, a: Pipe) -> I {
   let mut w = 0;
   if a.on() {
      for i in 0..4 + t {
         let m = color_at(t, i) + color_at(t, i + 1);
         if a.pal() & m == m && (a.near & m).count_ones() == 1 { w |= 1 << i; }
      }
   }
   w
}
// icon pairs D ACE v BDF, ACF v BDE. P F+diag v inner.
fn icons(t: I) -> I {
   if t == D {
      4
   } else {
      10
   }
}
fn triple(t: I, k: I) -> Color {
   let j = k / 2;
   let x = if t == D { 5 | (16 << j) } else { 32 | color_at(t, j) | color_at(t, j + 2) };
   if k % 2 == 0 {
      x
   } else {
      x ^ 63
   }
}
fn pay(t: I, a: Pipe, k: I) -> bool {
   if !a.on() || wall(t, a) != 0 { return false; }
   let x = triple(t, k);
   if a.pal() & x != x { return false; }
   match a.t {
      S => (a.g.color(3) & !x) != 0,
      T => true,
      _ if t == P => a.hot != 0 && (a.l | a.r) & !x != 0,
      _ => a.id == 30 || a.id == 29 && a.hot == 0,
   }
}

fn cover(v: &[u64]) -> I {
   if let Some(&x) = v.first() {
      bits(x)
         .map(|i| 1 + cover(&v.iter().copied().filter(|&y| y >> i & 1 == 0).collect::<Vec<_>>()))
         .min()
         .unwrap_or(10)
   } else {
      0
   }
}
struct Charge {
   n: I,
   yes: Vec<Vec<I>>,
   max: Vec<Vec<I>>,
}
impl Charge {
   fn init(t: I, rays: &[Vec<Ray>]) -> Self {
      let n = icons(t);
      let yes = vec_n(ty(t).p.len(), |p| vec_n(n, |k| pay(t, pipe(t, p), k) as I));
      let mut max = vec![vec![10; n]; yes.len()];
      for (x, v) in book().sp.iter().zip(rays) {
         for r in [0, 1] {
            if x[r].t != t { continue; }
            for &g in &ty(t).sym {
               let p = g.p(t, x[r].p);
               for k in 0..n {
                  let c: Vec<_> = v
                     .iter()
                     .filter(|y| yes[g.p(t, y.q[r])][k] > 0)
                     .map(|y| pipe(x[1 - r].t, y.q[1 - r]).spent)
                     .collect();
                  max[p][k] = cover(&c).min(10);
               }
            }
         }
      }
      for p in 0..yes.len() { for k in 0..n { if yes[p][k] > 0 { assert!(max[p][k ^ 1] <= 2) } } }
      Self { n, yes, max }
   }
}

type Six = [I; 6];
type Cell = [I; 5]; // seam slots, z[0]=0
#[derive(Clone, Copy, Hash, Eq, PartialEq)]
struct Cut {
   z: Cell,
   x: Six, // quiet pipe
}
fn good(z: &Cell, n: I) -> bool {
   let d = |i: I| (z[(i + 1) % n] + 6 - z[i]) % 6;
   (0..n).all(|i| d(i) <= 3) && (0..n).map(d).sum::<I>() == 6
}
fn advance(z: &Cell, n: I, b: I) -> Option<Cell> {
   for i in 0..n {
      let j = (i + 1) % n;
      if z[i] % 3 == z[j] % 3 && (b >> i) & (b >> j) & 1 == 1 { return None; }
   }
   let mut r = *z;
   for j in 0..n { r[j] = (z[j] + 6 - ((b >> j) & 1) + (b & 1)) % 6; }
   good(&r, n).then_some(r)
}
fn sh(t: I, a: Pipe) -> Color { PAL[t] & (if a.on() { a.pal() } else { a.l | a.r }) }

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Effect {
   sh: Color,
   near: Color,
   l: I,
   r: I,
}
impl Effect {
   fn geom(self, t: I, z: &Cell, b: I, i: I) -> bool {
      (0..4 + t).all(|j| {
         let m = color_at(t, j) | color_at(t, j + 1);
         let need = 1 - ((b >> j) & 1);
         let d = (i + 6 - z[j]) % 6;
         (self.near & m == 0 || (need..=3).contains(&d))
            && (self.sh & !self.near & m == 0 || (need..=3).contains(&((d + 3) % 6)))
      })
   }
}
struct Harp {
   t: I,
   node: Vec<Cut>,
   index: HashMap<Cut, I>,
   note: Vec<Effect>,
   out: Vec<Vec<Beat>>,
}
type Tune = [u16; 6];

#[derive(Clone, Copy)]
struct Beat {
   dst: u16,
   crossed: u16,
   tune: Tune,
}
fn sext(a: &Table, m: [Mask; 6], mut f: impl FnMut(&Six)) {
   fn go(a: &Table, y: &mut Six, i: I, m: &[Mask; 6], f: &mut impl FnMut(&Six)) {
      if i == 6 { return f(y); }
      let mut z = m[i];
      for j in 0..i { z.cut(&a[y[j]][2 * (i - j)]); }
      for p in z.iter() {
         y[i] = p;
         go(a, y, i + 1, m, f);
      }
   }
   go(a, &mut [0; 6], 0, &m, &mut f);
}

impl Harp {
   fn new(t: I, a: &Table) -> Self {
      let quiet = |l: Color, p: Pipe| {
         ty(t).p.iter().position(|q| !q.on() && (q.l, q.r, q.near) == (l, l, l & p.near)).unwrap()
      };
      let note: Vec<_> = ty(t)
         .p
         .iter()
         .map(|&x| Effect { sh: sh(t, x), near: x.near, l: quiet(x.l, x), r: quiet(x.r, x) })
         .collect();
      let n = t + 4;
      let mut cells = vec![];
      let mut node = vec![];
      for mut j in 0..6usize.pow(n as u32 - 1) {
         let mut z = [0; 5];
         for i in 1..n {
            z[i] = j % 6;
            j /= 6;
         }
         if !good(&z, n) { continue; }
         cells.push(z);
         let m = from_fn(|i| {
            (0..a.len())
               .filter(|&p| {
                  let e = note[p];
                  e.l == p && e.r == p && a[p][0].get(p) && e.geom(t, &z, 0, i)
               })
               .collect()
         });
         sext(a, m, |x| node.push(Cut { z, x: *x }));
      }
      let index: HashMap<_, _> = node.iter().enumerate().map(|(i, &c)| (c, i)).collect();
      let mut out = vec![vec![]; node.len()];
      for z in cells {
         for b in 0..1 << n {
            let Some(r) = advance(&z, n, b) else { continue; };
            let m = from_fn(|i| {
               (0..a.len())
                  .filter(|&j| {
                     if !a[j][0].get(j) { return false; }
                     let e = note[j];
                     e.geom(t, &z, b, i)
                        && note[e.l].geom(t, &z, 0, i)
                        && note[e.r].geom(t, &r, 0, i + (b & 1))
                  })
                  .collect()
            });
            sext(a, m, |y| {
               let x = y.map(|j| note[j].l);
               let Some(&s) = index.get(&Cut { z, x }) else { return; };
               let mut x = y.map(|j| note[j].r);
               x.rotate_right(b & 1);
               if let Some(&d) = index.get(&Cut { z: r, x }) {
                  out[s].push(Beat { dst: short(d), crossed: short(b), tune: y.map(short) });
               }
            });
         }
      }
      Harp { t, node, index, note, out }
   }
}

// lanes, atoms. First icons(t) lanes for payments.
const L: I = 16;
type Emblem = (I, I, I);
fn emblem(t: I, a: Pipe) -> Vec<(I, Emblem)> {
   let mut v = vec![];
   for k in 0..icons(t) {
      if !pay(t, a, k) { continue; }
      let r = triple(t, k);
      let lobe = a.near & r;
      let sign = if t == P {
         0
      } else if (a.l | a.r) & 15 == 0 {
         ((a.r & r) > 0) as I
      } else {
         ((a.l & 15) > 0) as I
      };
      v.push((k, (lobe, sign, 0)));
   }
   for i in bits(wall(t, a) as u64) {
      if t == P {
         v.push((10 + i, (a.l, a.r, a.near & color_at(t, i))));
      } else {
         let j = (i + if a.near & (1 << i) != 0 { 3 } else { 1 }) % 4;
         v.push((4 + j % 2, (a.l, a.r, j)));
      }
   }
   v.sort();
   v.dedup();
   v
}
struct Ink {
   lanes: Vec<Vec<I>>, // atoms in each lane
   lane: Vec<I>,
   code: Vec<u8>,
   mark: Vec<Vec<I>>, // atoms per note
}
type Pair = [u8; 2];
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default, Debug)]
struct Places([Pair; L]); // (code<<3)+slot; code 1-based
impl Ink {
   fn new(h: &Harp) -> Self {
      let mut index = BTreeMap::new();
      let mut lanes = vec![vec![]; L];
      let mut lane = vec![];
      let mut code = vec![];
      let mark: Vec<_> = ty(h.t)
         .p
         .iter()
         .map(|&p| {
            emblem(h.t, p)
               .into_iter()
               .map(|e| {
                  let j = intern(&mut index, e);

                  if j == lane.len() {
                     lane.push(e.0);
                     lanes[e.0].push(j);
                     assert!(lanes[e.0].len() < 32);
                     code.push(lanes[e.0].len() as u8);
                  }
                  j
               })
               .collect::<Vec<_>>()
         })
         .collect();
      Ink { lanes, lane, code, mark }
   }
}
impl Places {
   const ZERO: Self = Self([[0; 2]; L]);
   fn plus(self, b: Self) -> Self {
      // if total<=2
      Self(from_fn(|i| {
         let ([x, s], [y, t]) = (self.0[i], b.0[i]);
         [x.max(y), x.min(y) | s | t]
      }))
   }
   fn add(&mut self, k: &Ink, a: I, i: I) {
      let p = &mut self.0[k.lane[a]];
      assert!(p[1] == 0);
      p[1] = 8 * k.code[a] + i as u8;
      if p[1] > p[0] { p.swap(0, 1); }
   }
   fn each(&self, k: &Ink, mut f: impl FnMut(I, I)) {
      for (i, p) in self.0.iter().enumerate() {
         for &x in p { if x != 0 { f(k.lanes[i][x as I / 8 - 1], x as I % 8) } }
      }
   }
   fn erase(mut self) -> Self {
      for x in self.0.iter_mut().flatten() { *x &= !7; }
      self
   }
   fn len(&self, i: I) -> I { self.0[i].iter().filter(|&&x| x != 0).count() }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
struct Profile {
   free: I,
   total: Places,
}
struct Turn {
   lane: Vec<I>,
   atom: Vec<I>,
   node: Vec<I>,
   slot: Vec<Six>,
}
impl Turn {
   fn new(h: &Harp, k: &Ink, g: G) -> Self {
      let t = h.t;
      let n = 4 + t;
      let seam = |j: I| g.color(color_at(t, j + g.rev() as I)).trailing_zeros() as I;
      let mut slot = vec![];
      let node = h
         .node
         .iter()
         .map(|c| {
            // images of slot vectors i -> off ±i
            let angle = |i: I| g.gap(i) % 6;
            let zone = |i: I| angle(i + (g.rev() as I));
            let mut z = [0; 5];
            for j in 0..n { z[seam(j)] = (zone(c.z[j]) + 3 * (g.rev() as I)) % 6; }
            let off = 6 - z[0];
            for j in 0..n { z[j] = (z[j] + off) % 6; }
            let mut x = [0; 6];
            for i in 0..6 { x[(angle(i) + off) % 6] = g.p(t, c.x[i]); }
            slot.push(from_fn(|i| (zone(i) + off) % 6));
            h.index[&Cut { z, x }]
         })
         .collect();
      let m = icons(t);
      let r = if t == D { 2 } else { 5 };
      let mut lane = vec_n(m, |i| (0..m).find(|&j| g.color(triple(t, i)) == triple(t, j)).unwrap());
      for i in 0..r { lane.push(m + seam(i) % r); }
      let mut atom = vec![I::MAX; k.code.len()];

      let mark = |p: I| &k.mark[p];
      for p in 0..h.note.len() {
         for &a in mark(p) {
            let b = *mark(g.p(t, p)).iter().find(|&&x| k.lane[x] == lane[k.lane[a]]).unwrap();
            atom[a] = b;
         }
      }
      for p in 0..h.note.len() {
         let mut x: Vec<_> = mark(p).iter().map(|&a| atom[a]).collect();
         let mut y = mark(g.p(t, p)).clone();
         x.sort();
         y.sort();
         assert_eq!(x, y);
      }
      Turn { node, slot, atom, lane }
   }
   fn profile(&self, k: &Ink, p: &Profile) -> Profile {
      let mut total = Places::ZERO;
      p.total.each(k, |a, _| total.add(k, self.atom[a], 0));
      Profile { total, free: bits(p.free as u64).map(|i| 1 << self.lane[i]).sum() }
   }
   fn places(&self, k: &Ink, p: &Places, n: I) -> Places {
      let mut x = Places::ZERO;
      p.each(k, |a, i| x.add(k, self.atom[a], self.slot[n][i]));
      x
   }
}
