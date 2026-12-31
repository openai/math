fn faces(x: I, y: I, g: G) -> bool {
   let side = |x, y, h: G| {
      (0..4 + x).any(|j| (!h.color(PAL[y]) & 63) & !(color_at(x, j) | color_at(x, j + 1)) == 0)
   };
   side(x, y, g) && side(y, x, g.inv())
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct Bow {
   p: [I; 2],
   d: I,
}
fn bow(p: I, d: I, q: I) -> Bow {
   if (d, p) <= (neg(d), q) {
      Bow { p: [p, q], d }
   } else {
      Bow { p: [q, p], d: neg(d) }
   }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct Arm {
   i: I,
   b: Bow,
   // Some for Step and Face. Port g near -> far.
   far: Option<(Port, Bow)>,
}
impl Arm {
   fn rev(self) -> Self {
      match self.far {
         None => self,
         Some((p, b)) => Self { i: p.i, b, far: Some((Port { i: self.i, g: p.g.inv() }, self.b)) },
      }
   }
}
fn spot(s: &Square, u: I) -> Option<I> {
   let d = s.gap(u);
   if d == 0 { return (s.corner(u ^ 1).t < T).then(|| u ^ 1); }
   (d != 6
      && s.c[u ^ 3].map_or(false, |y| {
         y.t < T
            && y.p.iter().all(|&p| pipe(y.t, p).on())
            && faces(s.corner(u).t, y.t, s.corner(u).g.inv().mul(y.g))
      }))
   .then(|| u ^ 3)
}

impl Poly {
   fn frames(&self, k: I) -> Vec<I> {
      let mut v = if k < self.k {
         self.edges[k].iter().map(|e| e.a).collect::<Vec<_>>()
      } else {
         self.edges[k - 1].iter().map(|e| e.b).collect()
      };
      v.sort_unstable();
      v.dedup();
      v
   }
   fn focus(&mut self, b: &Band, q: &Quire, s: &Shape, mut ok: impl FnMut(Arm) -> bool) -> bool {
      self.build(b, q, s);
      if !self.trim() { return false; }
      let mut pos = [0; 4];
      let mut j = 0;
      for e in &s.e {
         pos[e.src] = j;
         j += b.c[e.id].l.len();
         if !self.cycle { pos[e.dst()] = j; }
      }
      let s = s.square();
      for u in 0..4 {
         if !s.c[u].is_some_and(|x| x.t < T && x.p.iter().all(|&p| pipe(x.t, p).on())) { continue; }
         let here = |u: I, g: G, second: bool| {
            let [a, b] = s.corner(u).p.map(|p| g.p(s.corner(u).t, p));
            if second {
               bow(a, 0, a)
            } else {
               bow(a, g.gap(s.gap(u)), b)
            }
         };
         let j = pos[u];
         let list = self.frames(j);
         let local = |p: Port| Arm { i: p.i, b: here(u, p.g, false), far: None };

         if let Some(v) = spot(s, u) {
            let g = s.corner(v).g.inv().mul(s.corner(u).g);
            let l = pos[v];
            let mut keep = Bag::new();
            let mut dirty = false;
            let copy = self.edges.clone();
            let key = |t: Post| (t.bar, t.l, t.m, t.t);
            for a in list {
               let p = q.frame[self.d[u].key[a]];
               self.edges.clone_from(&copy);
               self.edges[j].retain(|e| e.a == a);
               if !self.trim() { continue; }

               for c in self.frames(l) {
                  let r = q.frame[self.d[v].key[c]];
                  let far = Some((r.compose(g.mul(p.g.inv())), here(v, r.g, s.gap(u) == 0)));
                  if !ok(Arm { far, ..local(p) }) {
                     dirty = true;
                     if l < self.k {
                        self.edges[l].retain(|e| e.a != c);
                     } else {
                        self.edges[l - 1].retain(|e| e.b != c);
                     }
                  }
               }
               if self.trim() { for e in self.edges.iter().flatten() { keep.insert(key(e.post)); } }
            }
            self.edges = copy;
            if dirty {
               if keep.is_empty() { return false; }
               for es in &mut self.edges { es.retain(|e| keep.contains(&key(e.post))); }
            }
         } else {
            let mut yes = vec![false; self.n[j]];
            for a in list { yes[a] = ok(local(q.frame[self.d[u].key[a]])); }
            self.edges[j].retain(|e| yes[e.a]);
            if !self.trim() { return false; }
         }
      }
      true
   }
}

fn collect(b: &Band, q: &Quire) -> Bag<Arm> {
   let mut t = Bag::new();
   let mut p = Poly::new(q);
   for &i in &b.sq {
      for s in b.shapes(i) {
         p.focus(b, q, &s, |a| {
            t.insert(a);
            true
         });
      }
   }
   t
}

fn delta(x: I, y: I) -> I { (y + 24 - x) % 24 }
fn dy(x: I, y: I) -> I {
   let d = delta(x, y);
   d / 4 * 2 + I::from(d % 4 != 0)
}
// detect genuine arc (in some gap codes ±1, ±2)
fn arc(v: &Voice, p: I, d: I, q: I) -> Color {
   if v.t != D { return 0; }
   if d > 6 { return arc(v, q, neg(d), p); }
   if !(1..=2).contains(&d) { return 0; }
   let a = pipe(D, p).r;
   if (a == 5 || a == 10)
      && !v.a.ps.iter().any(|&w| {
         let r = pipe(D, w);
         r.l == a && r.r != a && v.a.get(p, 1, w) && v.a.get(w, 1, q)
      })
   {
      a
   } else {
      0
   }
}

type Air = HashMap<(I, Port), u8>; // 1 short, 2 unit, 4 exterior <2, 8 otherwise

fn less(c: [I; 2], d: [I; 2]) -> bool {
   // open intersection cap
   delta(c[0], d[0]) < delta(c[0], c[1]) || delta(d[0], c[0]) < delta(d[0], d[1])
}
fn cap(x: [I; 2]) -> [I; 2] {
   if x[0] != x[1] {
      x
   } else {
      [(x[0] + 20) % 24, (x[0] + 4) % 24]
   }
}

fn wind(v: &Voice, a: Bow, b: Bow, x: [I; 2], y: [I; 2]) -> u8 {
   let (c, d) = (cap(x), cap(y));
   let mut mask =
      if less(c, d) || (a.d == 5 && (b.d == 0 || b.d >= 4)) || (b.d == 5 && (a.d == 0 || a.d >= 4)) {
         7
      } else {
         15
      };
   for (t, e) in [(x, d), (y, c)] {
      if t[0] == t[1] {
         mask &= if e.contains(&t[0]) {
            2
         } else if delta(e[0], t[0]) < delta(e[0], e[1]) {
            1
         } else {
            12
         };
      }
   }

   let chord = |x, y| {
      let d = dy(x, y);
      match d.min(neg(d)) {
         0 | 1 => 1,
         2 => 2,
         6 => 8,
         _ => 4,
      }
   };
   if a.d == 0 && b.d == 0 { mask &= chord(x[0], y[0]); }
   for i in 0..2 { for j in 0..2 { if c[i] == d[j] { mask &= chord(c[i ^ 1], d[j ^ 1]); } } }
   if a.d != 0 && b.d != 0 {
      for j in 0..2 {
         if arc(v, a.p[0], dy(x[0], y[j]), b.p[j]) | arc(v, a.p[1], dy(x[1], y[j ^ 1]), b.p[j ^ 1]) == 15
         { mask &= 3; }
      }
   }
   mask
}

// viable cross angle gap matrix; enumerator precompute
type Table4 = Vec<Vec<Vec<([I; 2], [I; 2], [[I; 2]; 2])>>>;
fn dirs4() -> Table4 {
   let mut z = vec![vec![vec![]; 12]; 12];
   let mut seen = Bag::new();
   for a in 0..24 {
      for b in 0..24 {
         for c in 0..24 {
            let (x, y) = ([0, a], [b, c]);
            let d = dy(0, a);
            let e = dy(b, c);
            let m = x.map(|p| y.map(|q| dy(p, q)));
            if seen.insert((d, e, m)) { z[d][e].push((x, y, m)); }
         }
      }
   }
   z
}
fn compatible(t: &Table4, vs: &[Voice], r: &Air, a: Arm, b: Arm) -> bool {
   let v = &vs[a.i];
   let mask = if let (Some((p, _)), Some((q, _))) = (a.far, b.far) {
      let y = q.compose(p.g.inv());
      if faces(vs[q.i].t, vs[p.i].t, y.g) {
         8 | r.get(&(p.i, y)).copied().unwrap_or(0)
      } else {
         15
      }
   } else {
      15
   };

   if a == b { return true; }
   'ray: for &(x, y, d) in &t[a.b.d][b.b.d] {
      for i in 0..2 { for j in 0..2 { if !v.a.get(a.b.p[i], d[i][j], b.b.p[j]) { continue 'ray; } } }
      if x == y { continue; }
      if mask == 15 || mask & wind(v, a.b, b.b, x, y) != 0 { return true; }
   }
   false
}

fn marked(v: &Voice, a: Bow) -> bool { a.p.iter().all(|&p| v.dot[p] != 0) }

fn narrow_air(vs: &[Voice], set: &mut Bag<Arm>) {
   let t = dirs4();
   // separate core
   let mut core = Bag::new();
   set.retain(|a| {
      let b = a.rev();
      if marked(&vs[a.i], a.b) || marked(&vs[b.i], b.b) {
         core.insert(*a);
         false
      } else {
         true
      }
   });
   fn scatter(air: &mut Air, set: &Bag<Arm>) {
      for &a in set {
         if let Some((p, _)) = a.far {
            if a.b.d != 0 {
               *air.entry((a.i, p)).or_default() |= if a.b.d == 4 {
                  2
               } else if a.b.d == 5 {
                  1
               } else {
                  4
               };
            }
         }
      }
   }
   let mut air = Air::new();
   scatter(&mut air, set);
   loop {
      let mut r = air.clone();
      scatter(&mut r, &core);
      let mut w = vec![Vec::<Vec<Arm>>::new(); vs.len()];
      for (i, v) in vs.iter().enumerate() {
         if v.t < T && v.live() {
            assert!(v.dot.iter().enumerate().all(|(p, &m)| m == 0 || pipe(v.t, p).on()));
            w[i] = vec![vec![]; v.n * v.n];
         }
      }
      for &a in &core {
         let v = &vs[a.i];
         for l in 0..2 {
            for j in bits(v.dot[a.b.p[l]] as u64) {
               for k in bits(v.dot[a.b.p[1 - l]] as u64) {
                  if j != k || a.b.d == 0 { w[a.i][j * v.n + k].push(a); }
               }
            }
         }
      }
      for d in &mut w {
         for v in d.iter_mut() {
            v.sort_unstable();
            v.dedup();
         }
         d.sort_unstable();
         d.dedup();
      }
      let v: Bag<_> = core
         .iter()
         .copied()
         .filter(|&a| {
            core.contains(&a.rev())
               && w[a.i].iter().all(|d| d.iter().any(|&b| compatible(&t, vs, &r, a, b)))
         })
         .collect();

      if core.len() == v.len() { break; }
      core = v;
   }
   set.extend(core);
}

impl Band {
   fn flare(&mut self) {
      let q = Quire::new(self);
      let mut set = collect(self, &q);
      narrow_air(&self.vs, &mut set);
      let mut jobs = std::mem::take(&mut self.sq);
      let v = par(
         &mut jobs,
         || Poly::new(&q),
         |p, _, &mut i| {
            let mut yes = false;
            for s in self.shapes(i) {
               if p.focus(self, &q, &s, |a| set.contains(&a)) {
                  yes = true;
                  p.vote(&q, &s);
               }
            }
            yes
         },
      );
      flags(&mut jobs, &v);
      self.sq = jobs;
      q.apply(self);
   }
}
