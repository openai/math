struct Marks {
   atom: Vec<I>,
   bit: Vec<u32>,
   pipe: Vec<u32>,
   twice: u32,
}
const BAN: u32 = 1 << 31;
impl Profile {
   fn marks(&self, l: &Lyre) -> Marks {
      let k = &l.k;
      let mut atom = vec![];
      let mut bit = vec![BAN; k.code.len()];
      let mut twice = 0;
      self.total.each(k, |a, _| {
         if bit[a] == BAN {
            assert!(atom.len() < 31);
            bit[a] = 1 << atom.len();
            atom.push(a);
         } else {
            twice |= bit[a]
         }
      });
      for i in bits(self.free as u64) { for &a in &k.lanes[i] { bit[a] = 0; } }
      let pipe = k.mark.iter().map(|v| v.iter().fold(0, |m, &a| m | bit[a])).collect();
      Marks { atom, bit, pipe, twice }
   }
   fn domain(&self, l: &Lyre, m: &Marks) -> Mask {
      let need: Vec<_> = (0..l.c.n).map(|i| self.total.len(i)).collect();
      (0..m.pipe.len())
         .filter(|&p| m.pipe[p] & BAN == 0 && (0..need.len()).all(|i| need[i] <= l.c.max[p][i]))
         .collect()
   }
}

type Slots = [u32; 6];
impl World {
   fn slots(&self, k: &Ink, m: &Marks) -> (Slots, Slots) {
      let mut s = [0; 6];
      let mut d = s;
      self.p.each(k, |a, i| {
         let z = m.bit[a];
         d[i] |= s[i] & z;
         s[i] |= z;
      });
      (s, d)
   }
}

impl Page {
   fn staffs(&self, l: &Lyre, m: &Marks, dom: &Mask) -> Pulse<6> {
      let slots: Vec<_> = self.w.iter().map(|x| x.slots(&l.k, m)).collect();
      let mut mk = vec![BAN; m.pipe.len()];
      for p in dom.iter() { mk[p] = m.pipe[p]; }
      // pointers by cut
      let mut head = vec![I::MAX; l.h.node.len()];
      let mut next = vec![];
      for (i, x) in self.w.iter().enumerate() {
         next.push(head[x.cut]);
         head[x.cut] = i;
      }
      let mut v = vec![];
      for (a, x) in self.w.iter().enumerate() {
         let (s, d) = slots[a];
         for e in &l.h.out[x.cut] {
            let mut b = head[e.dst as I];
            if b == I::MAX { continue; }
            let c = e.tune.map(|p| mk[p as I]);
            if (0..6).fold(0, |m, i| m | (c[i] & !s[i])) != 0 { continue; }
            let mut y = from_fn(|i| (s[i] ^ c[i]) | d[i] | c[(i + 1) % 6]);
            let end = e.crossed & 1 != 0;
            if end { y.rotate_right(1); }
            while b != I::MAX {
               if y == slots[b].0 { v.push(Arc { way: Way { a, b, end, vital: true }, y: e.tune }); }
               b = next[b];
            }
         }
      }
      v.sort_by_key(|r| r.way);
      Pulse { n: self.w.len(), e: v }
   }
}

#[derive(Clone, Copy)]
struct Label {
   slot: I,
   p: I,
}

struct Sheet {
   page: Page,
   m: Marks,
   c: Vec<Label>,
   r: Relation,
   pulse: Pulse<6>,
}
impl Sheet {
   fn new(page: Page, l: &Lyre, a: &Table) -> Self {
      let m = page.pf.marks(l);
      let mut pulse = page.staffs(l, &m, &page.pf.domain(l, &m));
      let n = a.len();
      for e in &mut pulse.e { for i in 0..6 { e.y[i] = short(i * n + e.y[i] as I); } }
      let c: Vec<_> = pulse.shrink(6 * n).into_iter().map(|i| Label { slot: i / n, p: i % n }).collect();
      let mut r = Relation::new(c.len());
      for (x, z) in c.iter().enumerate() {
         for (y, w) in c.iter().enumerate() {
            for k in 0..3 {
               let d = gap(z.slot, w.slot, k);
               if (d == 0 || m.pipe[z.p] & m.pipe[w.p] & !m.twice == 0) && a[z.p][d].get(w.p) {
                  r.add(x, y, k);
               }
            }
         }
      }
      Sheet { page, m, c, r, pulse }
   }
   fn clean(&mut self) {
      let old = self.pulse.shrink(self.c.len());
      if old.len() != self.c.len() {
         self.c = select(&self.c, &old);
         self.r = self.r.restrict(&old);
      }
      let v = self.pulse.states();
      if v.len() != self.page.w.len() { self.page.w = select(&self.page.w, &v); }
   }

   fn press(&mut self, t: I) {
      let d = self.m.atom.len();
      let colors = if t == D { 2 } else { 5 };
      assert!(d + colors < 32);
      let mut keep = vec![true; self.pulse.e.len()];
      let mut saw = vec![0u32; keep.len()];
      for (j, row) in self.r.batch.iter_mut().enumerate() {
         // compulsory supports
         let mut v = vec![Set::ZERO; d + colors];
         for y in j * B..(j * B + B).min(self.c.len()) {
            let p = self.c[y].p;
            for i in bits(self.m.pipe[p] as u64) { v[i].add(y % B); }
            for i in 0..colors {
               if pipe(t, p).l == color_at(t, i) + color_at(t, i + 2) { v[d + i].add(y % B); }
            }
         }
         self.pulse.test(row, |k, z| {
            for &y in &self.pulse.e[k].y {
               let y = y as I;
               if y / B == j && !z[EQ].get(y % B) { keep[k] = false; }
            }
            if keep[k] {
               let x = z[0] | z[1] | z[2];
               for (i, &w) in v.iter().enumerate() { saw[k] |= ((x & w).any() as u32) << i; }
            }
         });
      }
      for (b, x) in keep.iter_mut().zip(saw) {
         *b &= !x & ((1 << d) - 1) == 0 && (x >> d).count_ones() >= if t == D { 2 } else { 4 };
      }
      flags(&mut self.pulse.e, &keep);
      self.r.meet();
      self.clean();
   }
}

struct Shadow(Vec<Table>); // active near type. [pivot][q][d] far Mask
impl Shadow {
   fn new(t: I, s: &Source) -> Self {
      let n = ty(t).p.len();
      let mut v = vec![vec![Line::default(); n]; n];
      for &k in &s.sel {
         let sq = &book().sq[k];
         sq.each(|i, x, d| {
            if x.t != t { return; }
            for j in [0, 1] {
               if !pipe(t, x.p[j]).on() { continue; }
               let y = sq.corner(i ^ (1 << j));
               for &g in &ty(t).sym {
                  let p = g.p(t, x.p[j]);
                  let q = g.p(t, x.p[1 - j]);
                  let h = pipe(t, p).g.inv().mul(g).mul(x.g.inv()).mul(y.g);
                  v[p][q][g.gap(if j == 0 { d } else { neg(d) })].add(h.p(y.t, y.p[1 - j]));
               }
            }
         });
      }
      Shadow(v)
   }
}

#[derive(Clone, Copy)]
struct OptionY {
   y: I,
   k: I,
}
fn span(y: I, z: I) -> std::ops::Range<I> {
   if y < z {
      PRE..EQ
   } else if y > z {
      POST..3
   } else if y == EQ {
      EQ..POST
   } else {
      0..3
   }
}

impl Sheet {
   fn shade(&mut self, t: I, s: &Source, shadow: &Shadow, level: I) {
      let n = self.c.len();
      let d = self.m.atom.len();
      let mut groups = vec![vec![]; d];
      for x in 0..n {
         let p = self.c[x].p;
         let a = pipe(t, p);
         if !a.on() { continue; }
         for g in &mut groups { g.clear(); }
         for y in 0..n {
            for j in bits(self.m.pipe[self.c[y].p] as u64) {
               for k in 0..3 { if self.r.get(y, x, k) { groups[j].push(OptionY { y, k }); } }
            }
         }

         let far = &s.pair[a.t];
         let c = &self.c;
         let f = |u: I, k: I| &shadow.0[p][c[u].p][gap(c[x].slot, c[u].slot, 2 - k)];
         for y in 0..n {
            if level == 0 && self.m.pipe[c[y].p] == 0 { continue; }
            for k in 0..3 {
               if self.r.get(y, x, k) {
                  let ok = f(y, k).iter().any(|w| {
                     let line = &far[w];
                     (0..d).all(|j| {
                        let once = self.m.twice >> j & 1 == 0;
                        if once && self.m.pipe[c[y].p] >> j & 1 != 0 { return true; }
                        groups[j].iter().any(|&OptionY { y: z, k: l }| {
                           span(k, l).any(|h| {
                              let e = gap(c[y].slot, c[z].slot, h);
                              e != 0 && self.r.get(y, z, h) && line[e].meets(f(z, l))
                           })
                        })
                     })
                  });
                  if !ok {
                     self.r.del(y, x, k);
                     self.r.del(x, y, 2 - k);
                  }
               }
            }
         }
      }
   }
}

impl Sheet {
   fn live(&self) -> bool { !self.pulse.e.is_empty() }
   fn pairs(&self, mut f: impl FnMut(I, I, I)) {
      for (x, i) in self.c.iter().enumerate() {
         for (y, j) in self.c.iter().enumerate() {
            for k in 0..3 { if self.r.get(x, y, k) { f(i.p, gap(i.slot, j.slot, k), j.p); } }
         }
      }
   }
   fn limit(&mut self, ok: impl Fn(I, I, I) -> bool) {
      for (x, i) in self.c.iter().enumerate() {
         for (y, j) in self.c.iter().enumerate() {
            for k in 0..3 {
               if self.r.get(x, y, k) && !ok(i.p, gap(i.slot, j.slot, k), j.p) { self.r.del(x, y, k); }
            }
         }
      }
   }
   fn prepare(&mut self, t: I, s: &Source, sh: &Shadow, start: bool) {
      self.limit(|p, d, q| s.pair[t][p][d].get(q));
      if start {
         self.press(t);
         self.press(t);
         self.shade(t, s, sh, 0);
         self.press(t);
      }
      self.press(t);
      self.shade(t, s, sh, 1);
      self.press(t);
      self.press(t);
   }
}
fn develop(l: &Lyre, s: &Source, v: Vec<Page>) -> Vec<Sheet> {
   let t = l.h.t;
   let sh = Shadow::new(t, s);
   par(
      &mut v.into_iter().map(Some).collect::<Vec<_>>(),
      || (),
      |_, _, p| {
         let mut b = Sheet::new(p.take().unwrap(), l, &s.pair[t]);
         b.prepare(t, s, &sh, true);
         if b.live() {
            b.page.w.shrink_to_fit();
            b.pulse.e.shrink_to_fit();
            Some(b)
         } else {
            None
         }
      },
   )
   .into_iter()
   .flatten()
   .collect()
}

fn reflect(mut s: Source, music: &[Vec<Sheet>; 2]) -> Source {
   for t in 0..2 {
      let n = s.pair[t].len();
      let mut m = vec![Line::default(); n];
      for b in &music[t] { b.pairs(|p, d, q| m[p][d].add(q)); }
      let mut a = vec![Line::default(); n];
      for &g in &ty(t).sym {
         for p in 0..n {
            for d in 0..12 { for q in m[p][d].iter() { a[g.p(t, p)][g.gap(d)].add(g.p(t, q)); } }
         }
      }
      s.pair[t] = a;
   }
   s.trim().paths()
}
fn cascade(s: Source, music: &mut [Vec<Sheet>; 2]) -> Source {
   let s = reflect(s, music);
   for t in 0..2 {
      let sh = Shadow::new(t, &s);
      par(&mut music[t], || (), |_, _, b| b.prepare(t, &s, &sh, false));
      music[t].retain(Sheet::live);
   }
   s
}
