fn fans(t: I, a: &Table) -> Vec<Vec<I>> {
   let active: Mask = (0..a.len()).filter(|&p| pipe(t, p).spent != 0 && a[p][0].any()).collect();
   let compat = vec_n(a.len(), |p| {
      let mut v = Mask::default();
      for d in 1..12 { v.or(&a[p][d]); }
      v
   });
   fn grow(out: &mut Vec<Vec<I>>, comp: &[Mask], m: &Mask, cur: &mut Vec<I>) {
      out.push(cur.clone());
      let mut next = *m;
      for p in m.iter() {
         next.del(p);
         cur.push(p);
         grow(out, comp, &next.and(&comp[p]), cur);
         cur.pop();
      }
   }
   let mut v = vec![];
   grow(&mut v, &compat, &active, &mut vec![]);
   v.retain(|l| {
      ty(t).sym.iter().all(|&g| {
         let mut z: Vec<_> = l.iter().map(|&p| g.p(t, p)).collect();
         z.sort();
         *l <= z
      })
   });
   v
}

#[derive(Clone)]
struct Dyads {
   // matrix, index0 dead
   ps: Vec<I>,
   ord: Vec<I>,
   mat: Vec<u16>,
}
impl Dyads {
   fn new(t: I, m: &Mask) -> Self {
      let mut ord = vec![0; ty(t).p.len()];
      let mut ps = vec![];
      for p in m.iter() {
         ps.push(p);
         ord[p] = ps.len();
      }
      Dyads { mat: vec![0; (ps.len() + 1).pow(2)], ps, ord }
   }
   fn blank(&self) -> Self {
      let mut b = self.clone();
      b.mat.fill(0);
      b
   }
   #[inline]
   fn at(&self, p: I, q: I) -> I { self.ord[p] * (self.ps.len() + 1) + self.ord[q] }
   fn gaps(&self, p: I, q: I) -> u16 { self.mat[self.at(p, q)] }
   fn get(&self, p: I, d: I, q: I) -> bool { self.gaps(p, q) >> d & 1 != 0 }
   fn add(&mut self, p: I, d: I, q: I) {
      let k = self.at(p, q);
      self.mat[k] |= 1 << d;
   }
   fn each(&self, mut f: impl FnMut(I, I, u16)) {
      for &p in &self.ps {
         let k = self.ord[p] * (self.ps.len() + 1) + 1;
         for (&q, &mask) in self.ps.iter().zip(&self.mat[k..]) { if mask != 0 { f(p, q, mask); } }
      }
   }
   fn limit(&mut self, ok: impl Fn(I, I, I) -> bool) {
      for &p in &self.ps {
         for &q in &self.ps {
            let i = self.at(p, q);
            let j = self.at(q, p);
            for d in bits(self.mat[i] as u64) {
               if !ok(p, d, q) {
                  self.mat[i] &= !(1 << d);
                  self.mat[j] &= !(1 << neg(d));
               }
            }
         }
      }
   }

   fn clean(&mut self, t: I) {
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
   fn sheet(t: I, b: &Sheet) -> Self {
      let mut a = Self::new(t, &b.c.iter().map(|x| x.p).collect());
      b.pairs(|p, d, q| a.add(p, d, q));
      a
   }
}

fn roll(a: u16, d: I) -> u16 { ((a << d) | (a >> (12 - d))) & 4095 }
fn sumset(d: I, mut a: u16) -> u16 {
   if d & 1 != 0 {
      let v = a & 0xaaa;
      a |= roll(v, 1) | roll(v, 11);
   }
   roll(a, d)
}

struct Voice {
   t: I,
   a: Dyads,
   n: I,
   dot: Vec<u32>,
   twice: u32,
   sheet: Option<Sheet>,
   tip: Vec<I>, // each mandatory exact pipe
}
impl Voice {
   fn crown(t: I, b: Sheet) -> Self {
      Voice {
         t,
         a: Dyads::sheet(t, &b),
         n: b.m.atom.len(),
         dot: b.m.pipe.iter().map(|x| x & !BAN).collect(),
         twice: b.m.twice,
         sheet: Some(b),
         tip: vec![],
      }
   }
   fn bell(t: I, h: &Table, tip: Vec<I>) -> Self {
      let n = tip.len();
      assert!(n < 32);
      let mut dot = vec![0; h.len()];
      for (i, &p) in tip.iter().enumerate() { dot[p] = 1 << i; }
      let m: Mask =
         (0..h.len()).filter(|&p| h[p][0].any() && (dot[p] != 0 || pipe(t, p).spent == 0)).collect();

      let mut a = Dyads::new(t, &m);
      for p in m.iter() { for d in 0..12 { for q in h[p][d].and(&m).iter() { a.add(p, d, q); } } }
      let mut v = Voice { t, a, n, dot, twice: 0, sheet: None, tip };
      v.press();
      v
   }
   fn live(&self) -> bool { !self.a.ps.is_empty() }
   fn kill(&mut self) {
      self.a = Dyads::new(self.t, &Mask::default());
      if let Some(b) = &mut self.sheet {
         b.pulse.e = vec![];
         b.clean();
      }
   }
   fn press(&mut self) {
      if let Some(b) = &mut self.sheet {
         b.limit(|p, d, q| self.a.get(p, d, q));
         b.press(self.t);
         self.a = Dyads::sheet(self.t, b);
      } else {
         let a = self.a.clone();
         self.a.limit(|p, d, q| self.tip.iter().all(|&r| sumset(d, a.gaps(q, r)) & a.gaps(p, r) != 0));
      }
      self.a.clean(self.t);
      if !self.live() { self.kill(); }
   }
}

#[derive(Clone, Copy, PartialOrd, Ord, PartialEq, Eq, Hash, Debug)]
struct Port {
   i: I, // Voice
   g: G,
}
impl Port {
   fn compose(self, g: G) -> Self { Self { i: self.i, g: self.g.mul(g) } }
   fn pivot(self, z: Side) -> I { self.g.p(z.t, z.p) }
}

impl Ray {
   fn slot(self) -> I { ((self.d + 1) / 2) % 6 }
   fn end(self) -> bool { self.d % 2 == 0 }
   fn permits(self, z: Ray, k: I) -> bool {
      match (self.end(), z.end()) {
         (true, true) => k == EQ,
         (true, false) => k == POST,
         (false, true) => k == PRE,
         _ => true,
      }
   }
   fn diff(self, z: Ray, k: I) -> I { gap(self.slot(), z.slot(), k) }
}

#[derive(Clone)]
struct Stage {
   id: I,
   y: Vec<Ray>,
   h: Relation,
}
impl Stage {
   fn sp(&self) -> Spine { book().sp[self.id] }
   fn new(id: I, y: Vec<Ray>, s: &Source) -> Self {
      let sp = book().sp[id];
      let mut h = Relation::new(y.len());
      for (b, row) in h.batch.iter_mut().enumerate() {
         for (x, &w) in y.iter().enumerate() {
            for (i, &z) in y[b * B..].iter().take(B).enumerate() {
               for k in 0..3 {
                  if w.permits(z, k) {
                     let d = w.diff(z, k);
                     if (0..2).all(|r| s.pair[sp[r].t][w.q[r]][d].get(z.q[r])) { row[x][k].add(i); }
                  }
               }
            }
         }
      }
      Stage { id, y, h }
   }
   fn press(&mut self) {
      let sp = self.sp();
      let mut map = BTreeMap::new();
      let mut e = vec![];
      for (x, w) in self.y.iter().enumerate() {
         let u = w.slot();
         let p = pipe(sp[0].t, w.q[0]);
         let q = pipe(sp[1].t, w.q[1]);
         let a = intern(&mut map, (u, p.l, q.l));
         let b = intern(&mut map, ((u + w.end() as I) % 6, p.r, q.r));

         e.push(Arc { way: Way { a, b, end: w.end(), vital: u == 0 }, y: [short(x)] });
      }
      e.sort_by_key(|e| e.way);
      let p = Pulse { n: map.len(), e };
      for row in &mut self.h.batch { p.test(row, |_, _| ()); }
      self.h.meet();
   }
}

#[derive(Clone)]
struct Link {
   p: [Port; 2],
   row: Bits,
}
#[derive(Clone)]
struct Layer {
   sides: Vec<I>,
   v: Vec<Link>,
}
#[derive(Clone)]
struct Choir {
   s: Stage,
   l: Vec<Layer>,
}
struct Band {
   vs: Vec<Voice>,
   c: Vec<Choir>,
   sq: Vec<I>,
}
impl Choir {
   fn joined(&self) -> bool { self.l.len() == 1 }
   fn new(mut s: Stage, vs: &[Voice]) -> Self {
      s.press();
      let l = vec_n(2, |r| {
         let z = s.sp()[r];
         let mut v = vec![];
         let mut gs = ty(z.t).sym.clone();
         if r == 0 {
            // one per pivot pipe
            gs.sort_by_key(|g| g.p(z.t, z.p));
            gs.dedup_by_key(|g| g.p(z.t, z.p));
         }
         if !s.y.is_empty() {
            for (i, a) in vs.iter().enumerate() {
               if a.t == z.t {
                  for &g in &gs {
                     let p = g.p(z.t, z.p);
                     if a.a.get(p, 0, p) {
                        let mut row = Bits::new(s.y.len());
                        let map = &ty(z.t).perm[g.0];
                        for (x, w) in s.y.iter().enumerate() {
                           if a.a.get(p, g.gap(w.gap(r)), map[w.q[r]]) { row.add(x); }
                        }
                        v.push(Link { p: [Port { i, g }; 2], row });
                     }
                  }
               }
            }
         }
         Layer { sides: vec![r], v }
      });
      Choir { s, l }
   }

   fn tidy(&mut self) {
      let n = self.s.y.len();
      let mut votes = vec![true; n];
      for l in &self.l {
         let mut b = Bits::new(n);
         for k in &l.v { for (x, y) in b.0.iter_mut().zip(&k.row.0) { *x |= y; } }
         for x in 0..n { votes[x] &= b.get(x); }
      }
      let old: Vec<_> = (0..n).filter(|&x| votes[x] && self.s.h.get(x, x, EQ)).collect();
      if old.len() != n {
         self.s.y = select(&self.s.y, &old);
         self.s.h = self.s.h.restrict(&old);
         let mut ix = vec![I::MAX; n];
         for (i, &x) in old.iter().enumerate() { ix[x] = i; }
         for l in &mut self.l {
            for k in &mut l.v {
               let mut z = Bits::new(old.len());
               for x in k.row.iter() { if ix[x] < old.len() { z.add(ix[x]); } }
               k.row = z;
            }
         }
      }
      for l in &mut self.l { l.v.retain(|k| k.row.any()); }
   }
   fn receive(&mut self, vs: &[Voice]) {
      let sp = self.s.sp();
      for l in &mut self.l {
         for k in &mut l.v {
            for &r in &l.sides {
               let Port { i, g } = k.p[r];
               let f = &ty(sp[r].t).perm[g.0];
               let p = f[sp[r].p];
               let v = &vs[i];
               let mut saw = 0;
               let mut slots = 0;

               k.row.filter(|x| {
                  let w = self.s.y[x];
                  let q = f[w.q[r]];
                  let ok = v.a.get(p, g.gap(w.gap(r)), q);
                  if ok {
                     saw |= v.dot[q];
                     slots |= 1 << w.d;
                  }
                  ok
               });
               if saw != (1 << v.n) - 1 || slots != 4095 {
                  k.row.clear();
                  break;
               }
            }
         }
      }
      self.tidy();
   }
}
impl Band {
   fn new(s: &Source, v: [Vec<Sheet>; 2]) -> Self {
      let mut vs = vec![];
      for (t, l) in v.into_iter().enumerate() { for b in l { vs.push(Voice::crown(t, b)); } }
      for t in 2..4 { for l in fans(t, &s.pair[t]) { vs.push(Voice::bell(t, &s.pair[t], l)); } }
      let c =
         par(&mut s.rays(), || (), |_, id, y| Choir::new(Stage::new(id, std::mem::take(y), s), &vs));
      Band { vs, c, sq: s.sel.clone() }
   }
   fn receive(&mut self) { par(&mut self.c, || (), |_, _, c| c.receive(&self.vs)); }
   fn play(&mut self) {
      let mut jobs = vec_n(self.vs.len(), |_| vec![]);
      for c in &self.c {
         for l in &c.l { for &r in &l.sides { for k in &l.v { jobs[k.p[r].i].push((&c.s, r, k)); } } }
      }
      par(
         &mut self.vs,
         || (),
         |_, i, v| {
            if v.live() {
               let mut yes = v.a.blank();

               for &(s, r, k) in &jobs[i] {
                  let g = k.p[r].g;
                  let f = &ty(v.t).perm[g.0];
                  let p = f[s.sp()[r].p];
                  for x in k.row.iter() {
                     let w = s.y[x];
                     yes.add(p, g.gap(w.gap(r)), f[w.q[r]]);
                  }
               }
               v.a.limit(|p, d, q| !pipe(v.t, p).on() || yes.get(p, d, q));
               v.press();
            }
         },
      );
   }
}

impl Band {
   fn fork(&mut self, i: I) {
      let c = &mut self.c[i];
      let z = c.s.sp()[0];
      let marked = |k: &Link| {
         let p = k.p[0];
         self.vs[p.i].dot[p.pivot(z)] != 0
      };
      let mut d = c.clone();
      d.l[0].v.retain(marked);
      c.l[0].v.retain(|k| !marked(k));
      self.c.push(d);
   }
}
