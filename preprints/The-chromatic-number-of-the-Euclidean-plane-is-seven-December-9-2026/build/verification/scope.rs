impl Zone {
   fn cmp_phase(self, z: Zone) -> I {
      if self.layer < z.layer {
         PRE
      } else if z.layer < self.layer {
         POST
      } else {
         EQ
      }
   }
   fn gap(self, z: Zone) -> I { gap(self.slot, z.slot, self.cmp_phase(z)) }
   fn orders(self, z: Zone) -> std::ops::RangeInclusive<I> {
      if self.layer == z.layer && self.layer % 2 == 0 {
         PRE..=POST
      } else {
         let k = self.cmp_phase(z);
         k..=k
      }
   }
}
impl Square {
   fn layers(&self) -> I {
      if self.d % 2 == 0 {
         2
      } else {
         4
      }
   }
   fn axis(&self, i: I, j: I) -> Zone {
      let slot = if i >> j & 1 == 0 { 0 } else { 3 };
      if j == 0 {
         Zone { layer: self.layers() - 1, slot }
      } else {
         Zone { layer: 1, slot: (slot + self.d.div_ceil(2)) % 6 }
      }
   }
}
impl Stage {
   fn carries(&self, x: I, y: I, d: I) -> bool {
      let (v, w) = (self.y[x], self.y[y]);
      (0..3).any(|k| v.diff(w, k) == d && self.h.get(x, y, k))
   }
}
#[derive(Clone, Copy)]
struct Shot {
   z: Zone,
   p: [I; 4],
   m: [I; 4],
   x: [I; 4],
}
// indexed cyclically by bar; p = pipe at src
impl Band {
   fn scope(&self, s: &Shape) -> Vec<Shot> {
      assert_eq!(s.e.len(), 4);
      let sq = s.square();
      let mut v = vec![];
      for l in 0..sq.layers() * 6 {
         let z = Zone { layer: l / 6, slot: l % 6 };
         let mut out = vec![];
         for b in &s.e {
            let t = &self.c[b.id].s;
            let (u, w) = (sq.corner(b.src), sq.corner(b.dst()));
            let (a, y) = (sq.axis(b.src, b.j), sq.axis(b.src, 1 - b.j));
            let mut row = vec![vec![]; ty(u.t).p.len()];

            for (i, m) in b.v.iter().enumerate() {
               let r = m.r;
               let (g, h) = (m.g[r], m.g[r ^ 1]);
               let d = g.gap(a.gap(z));
               let e = g.gap(y.gap(z));
               for (x, f) in t.y.iter().enumerate() {
                  if f.gap(r) == d && t.carries(m.x, x, e) {
                     let p = g.inv().p(u.t, f.q[r]);
                     let q = h.inv().p(w.t, f.q[r ^ 1]);
                     row[p].push((q, i, x));
                  }
               }
            }
            out.push(row);
         }
         for (p0, list) in out[0].iter().enumerate() {
            for &(p1, a, e) in list {
               for &(p2, b, f) in &out[1][p1] {
                  for &(p3, c, g) in &out[2][p2] {
                     for &(p, d, h) in &out[3][p3] {
                        if p == p0 {
                           v.push(Shot { z, p: [p0, p1, p2, p3], m: [a, b, c, d], x: [e, f, g, h] });
                        }
                     }
                  }
               }
            }
         }
      }
      v
   }
}

struct Rim {
   shot: Vec<Shot>,
   ok: [Vec<Bits>; 4],
}
type Beam = [I; 4];
impl Poly {
   fn rim(&self, q: &Quire, b: &Band, s: &Shape) -> Rim {
      assert!(self.cycle && self.k == 4);
      let shot = b.scope(s);
      let ok = from_fn(|j| {
         let id = s.e[j].id;
         self.edges[j]
            .iter()
            .map(|e| {
               let row = &b.c[id].l[0].v[q.roll[id][0].link(e.post.t)].row;
               let mut m = Bits::new(shot.len());
               for (i, a) in shot.iter().enumerate() {
                  if a.m[j] == e.post.m && row.get(a.x[j]) { m.add(i); }
               }
               m
            })
            .collect()
      });
      Rim { shot, ok }
   }

   fn beams(&self) -> Vec<Beam> {
      assert!(self.cycle && self.k == 4);
      let out = vec_n(4, |j| {
         let mut a = vec![vec![]; self.n[j]];
         for (i, e) in self.edges[j].iter().enumerate() { a[e.a].push((e.b, i)); }
         a
      });
      // join halfway
      let mut v = vec![];
      let mut buckets = vec![vec![]; self.n[2]];
      let mut back = vec![vec![]; self.n[0]];
      for (c, list) in out[2].iter().enumerate() {
         for &(d, g) in list { for &(a, h) in &out[3][d] { back[a].push((c, g, h)); } }
      }
      for (a, y) in back.iter().enumerate() {
         for &(c, g, h) in y { buckets[c].push((g, h)); }
         for &(b, e) in &out[0][a] {
            for &(c, f) in &out[1][b] { for &(g, h) in &buckets[c] { v.push([e, f, g, h]); } }
         }
         for &(c, ..) in y { buckets[c].clear(); }
      }
      v
   }
   fn ports(&self, q: &Quire, s: &Shape, k: Beam) -> [Port; 4] {
      from_fn(|j| q.frame[self.d[s.e[j].src].key[self.edges[j][k[j]].a]])
   }
}
impl Rim {
   fn pick(&self, b: &Band, s: &Shape, k: Beam, ports: [Port; 4]) -> Vec<I> {
      let mut m = self.ok[0][k[0]].clone();
      for j in 1..4 { m.cut(&self.ok[j][k[j]]); }
      let mut v: Vec<I> = m.iter().collect();
      let mask = v.iter().fold(0u32, |w, &i| w | 1 << self.shot[i].z.index());
      if mask != (1 << (s.square().layers() * 6)) - 1 {
         v.clear();
         return v;
      }

      for (j, p) in ports.iter().enumerate() {
         let r = &b.vs[p.i];
         let a = &ty(r.t).perm[p.g.0];
         let mask = v.iter().fold(0, |w, &i| w | r.dot[a[self.shot[i].p[j]]]);
         if mask != (1 << r.n) - 1 {
            v.clear();
            break;
         }
      }
      v
   }
}

type Report = Vec<(I, I, Bits)>; // (choir, t, allowed shots projected)
fn hear(q: &Quire, b: &mut Band, reports: Report) {
   let mut maps = vec![HashMap::new(); b.c.len()];
   for (i, t, row) in reports {
      match maps[i].get_mut(&t) {
         None => { maps[i].insert(t, row); }
         Some(m) => { for (x, y) in m.0.iter_mut().zip(row.0) { *x |= y; } }
      }
   }
   for (i, map) in maps.iter().enumerate() {
      if !map.is_empty() {
         let r = &q.roll[i][0];
         let c = &mut b.c[i];
         assert!(c.joined());
         let mut notes = vec![vec![]; c.l[0].v.len()];

         for x in 0..c.s.y.len() {
            for t in r.span(x) {
               let a = &mut notes[r.link(t)];
               if r.yes[t].load(Relaxed) {
                  a.push((x, None));
               } else if let Some(m) = map.get(&t) {
                  r.vote(t);
                  a.push((x, Some(m)));
               }
            }
         }
         for (k, a) in c.l[0].v.iter_mut().zip(notes) {
            for j in 0..2 {
               let Port { i, g } = k.p[j];
               let v = &b.vs[i];
               'marks: for d in 0..v.n {
                  let mut mask = Bits::new(c.s.y.len());
                  for &(x, opt) in &a {
                     if v.dot[g.p(v.t, c.s.y[x].q[j])] >> d & 1 != 0 {
                        if let Some(r) = opt {
                           for (x, y) in mask.0.iter_mut().zip(&r.0) { *x |= *y; }
                        } else {
                           continue 'marks;
                        }
                     }
                  }
                  k.row.cut(&mask);
               }
            }
         }
      }
   }
   q.apply(b);
}
impl Band {
   fn telescope(&mut self, want: impl Fn(&Shape) -> bool + Sync, n: I) {
      let mut jobs = std::mem::take(&mut self.sq);
      let q = Quire::new(self);
      let v = par(
         &mut jobs,
         || Poly::new(&q),
         |p, _, &mut i| {
            let mut yes = false;
            let mut report = vec![];
            for s in self.shapes(i) {
               p.build(self, &q, &s);
               if p.trim() {
                  if p.cycle && p.k == 4 && want(&s) {
                     yes |= p.test(self, &q, &s, n, &mut report);
                  } else {
                     yes = true;
                     p.vote(&q, &s);
                  }
               }
            }
            (yes, report)
         },
      );
      flags(&mut jobs, &v.iter().map(|x| x.0).collect::<Vec<_>>());
      self.sq = jobs;
      hear(&q, self, v.into_iter().flat_map(|x| x.1).collect());
   }
}

impl Poly {
   fn test(&self, b: &Band, q: &Quire, s: &Shape, n: I, report: &mut Report) -> bool {
      let r = self.rim(q, b, s);
      let mut v = vec_n(4, |j| vec![Bits::new(b.c[s.e[j].id].s.y.len()); self.edges[j].len()]);
      let mut passed = false;
      let beams = self.beams();
      for &k in &beams {
         let ports = self.ports(q, s, k);
         let ix = r.pick(b, s, k, ports);
         if ix.is_empty() { continue; }

         let ix = if n == 0 { ix } else { r.scan(b, s, ix, ports, n - 1) };
         if !ix.is_empty() {
            passed = true;
            for j in 0..4 { for &i in &ix { v[j][k[j]].add(r.shot[i].x[j]); } }
         }
      }
      for (j, list) in v.into_iter().enumerate() {
         for (e, row) in self.edges[j].iter().zip(list) {
            if row.any() { report.push((s.e[j].id, e.post.t, row)); }
         }
      }

      passed
   }
}

impl Rim {
   fn scan(&self, b: &Band, s: &Shape, old: Vec<I>, ports: [Port; 4], rounds: I) -> Vec<I> {
      let n = s.square().layers();
      let z: Vec<_> = old.iter().map(|&i| self.shot[i].z).collect();
      let tracks = vec_n(4, |j| {
         let p = ports[j];
         let v = &b.vs[p.i];
         let map = &ty(v.t).perm[p.g.0];
         Track::new(
            v,
            p,
            n,
            old.iter().map(|&i| {
               let a = self.shot[i];
               Note { z: a.z, p: map[a.p[j]] }
            }),
         )
      });
      let path = Walk {
         p: serial(n, &z, |w| {
            let a = self.shot[old[w]];
            let p: [Pipe; 4] = from_fn(|j| pipe(s.square().corner(s.e[j].src).t, a.p[j]));
            (p.map(|p| p.l as u8), p.map(|p| p.r as u8))
         }),
         tag: vec![],
      };
      let mut w = Sweep { n, old, z, path, tracks };
      if rounds == 0 {
         w.trim(&b.vs, vec![true; w.old.len()]);
      } else {
         w.turn(&b.vs, rounds, |ix| zones(&ix.iter().map(|&i| self.shot[i].z).collect::<Vec<_>>(), n));
      }
      w.old
   }
}

fn zones(z: &[Zone], n: I) -> Relation {
   let mut h = Relation::new(z.len());
   for (j, m) in h.batch.iter_mut().enumerate() {
      let ok = vec_n(n, |layer| {
         let x = Zone { layer, slot: 0 };
         let mut b = Block::default();
         for (i, &y) in z[j * B..].iter().take(B).enumerate() { for k in x.orders(y) { b[k].add(i); } }
         b
      });
      for (w, x) in m.iter_mut().zip(z) { *w = ok[x.layer]; }
   }
   h
}
