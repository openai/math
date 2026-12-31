struct Ask {
   n: I,
   index: Vec<u32>,
}
impl Ask { fn at(&self, p: I, d: I, q: I) -> I { (p * self.n + q) * 12 + d } }
struct Warrant {
   y: u16,
   k: u8,
   bucket: u8,
   ask: [u32; 2],
}
struct Score {
   a: [Ask; 2],
   n: I,
   sides: Vec<I>,
   w: Vec<Vec<Warrant>>,
}
impl Score {
   fn new(s: &Stage, sides: &[I]) -> Self {
      let mut a = from_fn(|r| {
         let n = if sides.contains(&r) { ty(s.sp()[r].t).p.len() } else { 0 };
         Ask { n, index: vec![0; 12 * n * n] }
      });
      let mut n = 1u32;
      let w = vec_n(s.y.len(), |x| {
         let p = s.y[x];
         let mut v = vec![];
         for (j, b) in s.h.batch.iter().enumerate() {
            for k in 0..3 {
               for i in b[x][k].iter() {
                  let y = j * B + i;
                  let q = s.y[y];
                  let d = p.diff(q, k);
                  if d == 0 { continue; }
                  let bucket = if p.end() || q.end() || k == EQ { q.d } else { 12 };
                  let mut ask = [0; 2];
                  for &r in sides {
                     let z = a[r].at(p.q[r], d, q.q[r]);
                     let who = &mut a[r].index[z];
                     if *who == 0 {
                        *who = n;
                        n += 1;
                     }
                     ask[r] = *who;
                  }
                  v.push(Warrant { y: short(y), k: k as u8, bucket: bucket as u8, ask });
               }
            }
         }
         v
      });
      Self { a, n: n as I, sides: sides.to_vec(), w }
   }

   fn votes(&self) -> Vec<Vec<bool>> { self.w.iter().map(|v| vec![false; v.len()]).collect() }
   fn packet(&self, y: &[Ray], vs: &[Voice], links: &mut [Link], vote: &mut [Vec<bool>]) {
      let mut z = vec![Set::ZERO; self.n];
      z[0] = Set::ONE;
      let mut want: Vec<Set> = vec![];
      let mut twice: Vec<Set> = vec![];
      let mut hits: Vec<Vec<I>> = vec![vec![]; y.len()];
      for &r in &self.sides {
         let a = &self.a[r];
         let mut dict = HashMap::new();
         let mut pipe = vec![vec![]; a.n];
         let mut groups = BTreeMap::<Port, Set>::new();
         for (i, k) in links.iter().enumerate() { groups.entry(k.p[r]).or_default().add(i); }
         for (Port { i, g }, cols) in groups {
            let v = &vs[i];
            let f = &ty(v.t).perm[g.inv().0];
            v.a.each(|p, q, m| {
               let base = a.at(f[p], 0, f[q]);
               for d in bits(m as u64) {
                  let b = &mut z[a.index[base + g.gap(d)] as I];
                  *b = *b | cols;
               }
            });
            let mut goal = vec![Mask::default(); v.n];
            for p in 0..a.n { for j in bits(v.dot[p] as u64) { goal[j].add(f[p]); } }
            for (j, m) in goal.into_iter().enumerate() {
               let idx = *dict.entry(m).or_insert_with(|| {
                  let d = want.len();
                  want.push(Set::ZERO);
                  twice.push(Set::ZERO);
                  for p in m.iter() { pipe[p].push(d); }
                  d
               });
               want[idx] = want[idx] | cols;
               if v.twice >> j & 1 != 0 { twice[idx] = twice[idx] | cols; }
            }
         }
         for (w, h) in y.iter().zip(&mut hits) { h.extend_from_slice(&pipe[w.q[r]]); }
      }

      let mut cols = vec![Set::ZERO; y.len()];
      for (i, k) in links.iter().enumerate() { for x in k.row.iter() { cols[x].add(i); } }
      let waive: Vec<_> = want.iter().map(|x| Set::ONE ^ *x).collect();
      let mut saw = vec![Set::ZERO; want.len()];
      for x in 0..y.len() {
         let mut ok = cols[x];
         if !ok.any() { continue; }
         let mut slots = [Set::ZERO; 13];
         slots[y[x].d] = Set::ONE;
         saw.copy_from_slice(&waive);
         for &j in &hits[x] { saw[j] = Set::ONE ^ twice[j]; }
         for (w, v) in self.w[x].iter().zip(&mut vote[x]) {
            let i = w.y as I;
            let c = ok & cols[i] & z[w.ask[0] as I] & z[w.ask[1] as I];
            if c.any() {
               *v = true;
               let b = &mut slots[w.bucket as I];
               *b = *b | c;
               for &j in &hits[i] { saw[j] = saw[j] | c; }
            }
         }
         for b in slots.iter().take(12).chain(&saw) { ok = ok & *b; }
         cols[x] = ok;
      }
      for (i, k) in links.iter_mut().enumerate() { k.row.filter(|x| cols[x].get(i)); }
   }

   fn apply(self, h: &mut Relation, vote: &[Vec<bool>]) {
      for (x, w) in self.w.iter().enumerate() {
         for (a, &v) in w.iter().zip(&vote[x]) { if !v { h.del(x, a.y as I, a.k as I); } }
      }
      h.meet();
   }
}

impl Choir {
   fn ac(&mut self, vs: &[Voice]) {
      if self.s.y.is_empty() { return; }
      let mut idx: Vec<_> = (0..self.l.len()).collect();
      idx.sort_by_key(|&i| self.l[i].v.len());
      for i in idx {
         let l = &mut self.l[i];
         let score = Score::new(&self.s, &l.sides);
         let mut vote = score.votes();
         for w in l.v.chunks_mut(B) { score.packet(&self.s.y, vs, w, &mut vote); }
         score.apply(&mut self.s.h, &vote);
         self.tidy();
      }
      self.s.press();
      self.tidy();
   }
}
impl Band {
   fn ac(&mut self, all: impl Fn(&Choir) -> bool) {
      let mut v: Vec<_> = self.c.iter_mut().filter(|c| all(c)).collect();
      v.sort_by_key(|c| {
         std::cmp::Reverse(
            c.l.iter().map(|l| (B + l.v.len()) as u64).sum::<u64>() * (c.s.y.len() as u64).pow(2),
         )
      });
      par(
         &mut v,
         || (),
         |_, _, c| { c.ac(&self.vs); },
      );
   }
}

fn reversible(z: Spine) -> bool {
   z[0].t == z[1].t && ty(z[0].t).sym.iter().any(|g| g.p(z[0].t, z[0].p) == z[1].p)
}
type Needs = Vec<Vec<(I, u64)>>;
fn needs(s: &Stage, vs: &[Voice], r: I, k: &Link) -> Needs {
   let Port { i, g } = k.p[r];
   let v = &vs[i];
   let f = &ty(v.t).perm[g.0];
   let mut h = vec![Bits::new(s.y.len()); v.n + if r == 0 { 12 } else { 0 }];
   for x in k.row.iter() {
      let y = s.y[x];
      for d in bits(v.dot[f[y.q[r]]] as u64) { h[d].add(x); }
      if r == 0 { h[v.n + y.d].add(x); }
   }
   let mut z: Needs =
      h.into_iter().map(|b| b.0.into_iter().enumerate().filter(|&(_, x)| x != 0).collect()).collect();
   z.sort_by_key(|v| v.len());
   z
}
fn fills(n: &Needs, b: &Bits) -> bool { n.iter().all(|v| v.iter().any(|&(i, w)| b.0[i] & w != 0)) }
impl Choir {
   fn tie(&mut self, vs: &[Voice], limit: I) -> I {
      if self.joined() { return self.l[0].v.len(); }
      let [a, b] = [&self.l[0].v, &self.l[1].v];
      let mut want = vec![Bits::new(self.s.y.len()); a.len()];
      let mut far = vec![Bits::new(self.s.y.len()); b.len()];
      let cmp = reversible(self.s.sp());
      let nb: Vec<_> = b.iter().map(|w| needs(&self.s, vs, 1, w)).collect();
      let mut pairs = vec![];
      let mut count = 0;

      for (i, x) in a.iter().enumerate() {
         let na = needs(&self.s, vs, 0, x);
         for (j, y) in b.iter().enumerate() {
            if (!cmp || x.p[0].i <= y.p[1].i) && fills(&na, &y.row) && fills(&nb[j], &x.row) {
               for (z, w) in want[i].0.iter_mut().zip(&y.row.0) { *z |= w; }
               for (z, w) in far[j].0.iter_mut().zip(&x.row.0) { *z |= w; }
               count += 1;
               if count <= limit { pairs.push((i, j)); }
            }
         }
      }
      if count <= limit {
         let v = pairs
            .iter()
            .map(|&(i, j)| {
               let mut row = a[i].row.clone();
               row.cut(&b[j].row);
               Link { row, p: [a[i].p[0], b[j].p[1]] }
            })
            .collect();
         self.l = vec![Layer { sides: vec![0, 1], v }];
      } else {
         for (l, w) in self.l.iter_mut().zip([want, far]) {
            for (k, r) in l.v.iter_mut().zip(&w) { k.row.cut(r); }
         }
      }
      self.tidy();
      count
   }
}
impl Band {
   fn tie(&mut self, f: impl Fn(I) -> I + Sync) -> Vec<I> {
      par(&mut self.c, || (), |_, i, c| c.tie(&self.vs, f(i)))
   }
}
