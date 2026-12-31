const ROUND: [(I, I); 4] = [(0, 0), (1, 1), (3, 0), (2, 1)];
#[derive(Clone, Copy)]
struct Map {
   r: I, // side at start of bar
   x: I, // ray
   g: [G; 2],
}
#[derive(Clone)]
struct Bar {
   src: I,
   j: I,
   id: I,
   v: Vec<Map>,
}
impl Bar { fn dst(&self) -> I { self.src ^ (1 << self.j) } }
#[derive(Clone)]
struct Shape {
   sq: I,
   e: Vec<Bar>,
}
impl Shape {
   fn square(&self) -> &'static Square { &book().sq[self.sq] }
   fn cycle(&self) -> bool { self.e.len() == 4 }
}
impl Band {
   fn shapes(&self, sq: I) -> Vec<Shape> {
      let s = &book().sq[sq];
      let mut v = vec![Shape { sq, e: vec![] }];
      for (src, j) in ROUND {
         if let Some(c) = s.c[src] {
            let p = pipe(c.t, c.p[j]);
            if p.on() {
               let mut z = vec![];
               for (id, d) in self.c.iter().enumerate() {
                  if d.s.id == p.id {
                     let mut e = Bar { src, j, id, v: vec![] };
                     s.bar(src, j, |_, r, g, y| {
                        if let Ok(x) = d.s.y.binary_search(&y) { e.v.push(Map { r, x, g }); }
                     });
                     if !e.v.is_empty() {
                        for mut t in v.iter().cloned() {
                           t.e.push(e.clone());
                           z.push(t);
                        }
                     }
                  }
               }
               v = z;
            }
         }
      }
      for Shape { e, .. } in &mut v {
         if let Some(i) = e.windows(2).position(|w| w[0].dst() != w[1].src) { e.rotate_left(i + 1); }
         assert!(e.windows(2).all(|w| w[0].dst() == w[1].src));
      }
      v
   }
}

use std::sync::atomic::{AtomicBool, Ordering::Relaxed};
struct Roll {
   head: Vec<I>,
   col: Vec<u32>,
   yes: Vec<AtomicBool>,
}

impl Roll {
   fn new(s: &Stage, l: &Layer) -> Self {
      let mut head = vec![0; s.y.len() + 1];
      for k in &l.v { for x in k.row.iter() { head[x + 1] += 1; } }
      for i in 0..s.y.len() { head[i + 1] += head[i]; }
      let n = head[s.y.len()];
      let mut col = vec![0; n];
      let mut ptr = head.clone();
      for (i, k) in l.v.iter().enumerate() {
         for x in k.row.iter() {
            col[ptr[x]] = small(i);
            ptr[x] += 1;
         }
      }
      Roll { head, col, yes: vec_n(n, |_| AtomicBool::new(false)) }
   }
   fn span(&self, x: I) -> std::ops::Range<I> { self.head[x]..self.head[x + 1] }
   fn link(&self, t: I) -> I { self.col[t] as I }
   fn vote(&self, t: I) { self.yes[t].store(true, Relaxed); }
   fn apply(&self, l: &mut Layer) {
      for x in 0..self.head.len() - 1 {
         for t in self.span(x) { if !self.yes[t].load(Relaxed) { l.v[self.link(t)].row.del(x); } }
      }
   }
}

struct Quire {
   roll: Vec<Vec<Roll>>,
   base: Vec<I>,
   frame: Vec<Port>,
   code: [Vec<I>; 4],
}

impl Quire {
   fn new(b: &Band) -> Self {
      let roll = par(
         &mut b.c.iter().collect::<Vec<_>>(),
         || (),
         |_, _, c| c.l.iter().map(|l| Roll::new(&c.s, l)).collect(),
      );
      let code = from_fn(|t| {
         let mut c = vec![I::MAX; book().mul.len()];
         for (j, g) in ty(t).sym.iter().enumerate() { c[g.0] = j; }
         c
      });
      let mut frame = vec![];
      let base = vec_n(b.vs.len(), |i| {
         let n = frame.len();
         for &g in &ty(b.vs[i].t).sym { frame.push(Port { i, g }); }
         n
      });
      Self { roll, frame, base, code }
   }
   fn apply(&self, b: &mut Band) {
      par(
         &mut b.c,
         || (),
         |_, id, c| {
            for (r, l) in self.roll[id].iter().zip(&mut c.l) { r.apply(l); }
            c.tidy();
         },
      );
   }
}

struct Domain {
   lookup: Vec<I>,
   key: Vec<I>,
}
impl Domain {
   fn put(&mut self, x: I) -> I {
      if self.lookup[x] == I::MAX {
         self.lookup[x] = self.key.len();
         self.key.push(x);
      }
      self.lookup[x]
   }
   fn clear(&mut self) { for x in self.key.drain(..) { self.lookup[x] = I::MAX; } }
}
#[derive(Clone, Copy)]
struct Post {
   bar: I,
   l: I,
   m: I,
   t: I,
}
impl Post {
   fn roll<'a>(self, q: &'a Quire, s: &Shape) -> &'a Roll { &q.roll[s.e[self.bar].id][self.l] }
   fn vote(self, q: &Quire, s: &Shape) { self.roll(q, s).vote(self.t); }
}

#[derive(Clone, Copy)]
struct Chord {
   a: I,
   b: I,
   post: Post,
}
struct Poly {
   d: [Domain; 4],
   edges: [Vec<Chord>; 8],
   k: I,
   n: [I; 8],
   cycle: bool,
}
impl Poly {
   fn new(q: &Quire) -> Self {
      Poly {
         d: from_fn(|_| Domain { lookup: vec![I::MAX; q.frame.len()], key: vec![] }),
         edges: from_fn(|_| vec![]),
         k: 0,
         n: [0; 8],
         cycle: false,
      }
   }
   fn build(&mut self, b: &Band, q: &Quire, s: &Shape) {
      self.cycle = s.cycle();
      self.k = 0;
      for d in &mut self.d { d.clear(); }
      for l in &mut self.edges { l.clear(); }
      let mut pos = [0; 4];
      for (bar, e) in s.e.iter().enumerate() {
         pos[bar] = self.k;
         let c = &b.c[e.id];
         let sp = c.s.sp();
         for (m, h) in e.v.iter().enumerate() {
            for (l, r) in q.roll[e.id].iter().enumerate() {
               let list = &mut self.edges[self.k + if c.joined() || h.r == l { 0 } else { 1 }];
               for t in r.span(h.x) {
                  let k = &c.l[l].v[r.link(t)];
                  let mut ends = [m; 2];
                  for &j in &c.l[l].sides {
                     let p = k.p[j].compose(h.g[j]);
                     let i = q.base[p.i] + q.code[sp[j].t][p.g.0];
                     let d = if j == h.r { e.src } else { e.dst() };
                     ends[j ^ h.r] = self.d[d].put(i);
                  }
                  list.push(Chord { a: ends[0], b: ends[1], post: Post { bar, l, m, t } });
               }
            }
         }
         if !c.joined() { self.n[self.k + 1] = e.v.len(); }
         self.k += c.l.len();
      }

      for (&p, e) in pos.iter().zip(&s.e) { self.n[p] = self.d[e.src].key.len(); }
      if !self.cycle && self.k > 0 { self.n[self.k] = self.d[s.e.last().unwrap().dst()].key.len(); }
   }
   fn trim(&mut self) -> bool {
      let k = self.k;
      if k == 0 { return true; }
      if self.edges[..k].iter().any(Vec::is_empty) { return false; }
      let (start, m) = if self.cycle {
         let i = (0..k).min_by_key(|&i| self.n[i]).unwrap();
         (i, self.n[i])
      } else {
         (0, 1)
      };
      let at = |i: I| if self.cycle { (start + i) % k } else { i };
      let mut ok = vec_n(k, |i| vec![false; self.edges[i].len()]);
      for w in (0..m).step_by(B) {
         let seed = |i: I| {
            if !self.cycle {
               vec![Set::ONE; self.n[i]]
            } else {
               let mut v = vec![Set::ZERO; self.n[i]];
               for j in w..m.min(w + B) { v[j].add(j - w); }
               v
            }
         };
         let mut f = vec![seed(start)];
         for i in 1..k {
            let mut z = vec![Set::ZERO; self.n[at(i)]];
            for e in &self.edges[at(i - 1)] { z[e.b] = z[e.b] | f[i - 1][e.a]; }
            f.push(z);
         }
         let mut r = seed(at(k));
         for i in (0..k).rev() {
            let x = at(i);
            let mut z = vec![Set::ZERO; self.n[x]];
            for (e, v) in self.edges[x].iter().zip(&mut ok[x]) {
               *v |= (r[e.b] & f[i][e.a]).any();
               z[e.a] = z[e.a] | r[e.b];
            }
            r = z;
         }
      }
      for i in 0..k { flags(&mut self.edges[i], &ok[i]); }
      !self.edges[0].is_empty()
   }

   fn vote(&self, q: &Quire, s: &Shape) { for e in self.edges.iter().flatten() { e.post.vote(q, s); } }
}
