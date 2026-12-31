// layers count even. even open, odd single.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
struct Zone {
   layer: I,
   slot: I,
}
impl Zone {
   fn end(self, n: I) -> bool { self.layer == n - 1 }
   fn next(self, n: I) -> Zone {
      Zone { layer: ((self.layer + 1) & !1) % n, slot: (self.slot + self.end(n) as I) % 6 }
   }
   fn start(self) -> Zone { Zone { layer: self.layer & !1, ..self } }
   fn index(self) -> I { 6 * self.layer + self.slot }
}
#[derive(Clone, Copy)]
struct Note {
   z: Zone,
   p: I,
}
type Tag = (I, I); // staff arc, offset
struct Walk<const N: I> {
   p: Pulse<N>,
   tag: Vec<Tag>,
}
struct Track {
   port: Port,
   w: Option<Walk<6>>,
   // notes and projection shots→note id
   note: Vec<Note>,
   via: Vec<I>,
}
impl Track {
   fn new(v: &Voice, port: Port, n: I, keys: impl Iterator<Item = Note>) -> Self {
      let np = ty(v.t).p.len();
      const NIL: u16 = u16::MAX;
      let mut index = vec![NIL; np * 6 * n];
      let mut note = vec![];
      let at = |z: Zone, p: I| p * 6 * n + z.index();
      let via = keys
         .map(|k| {
            let x = &mut index[at(k.z, k.p)];
            if *x == NIL {
               *x = short(note.len());
               assert!(*x != NIL);
               note.push(k);
            }
            *x as I
         })
         .collect();
      let w = v.sheet.as_ref().map(|b| {
         let rev = port.g.rev();
         let mut e = vec![];
         let mut tag = vec![];

         let state = |i: I, l: I, o: I| (l / 2 * b.pulse.n + i) * 6 + o % 6;
         let project = |x: I, d: I| {
            let c = b.c[x];
            index[at(Zone { layer: d / 6, slot: (d + port.g.gap(c.slot)) % 6 }, c.p)]
         };
         assert!(n * 6 <= 64);
         let m = vec_n(b.c.len(), |x| {
            (0..6 * n).filter(|&i| project(x, i) != NIL).fold(0u64, |a, i| a | 1 << i)
         });
         for (j, r) in b.pulse.e.iter().enumerate() {
            let mask = r.y.iter().fold(!0, |a, &x| a & m[x as I]);
            for d in bits(mask) {
               let (l, o) = (d / 6, d % 6);
               let end = l == n - 1;
               let next = (l + 1) % n;
               let c = r.way;
               let (a, h) = if rev {
                  (state(c.b, l, o + c.end as I), state(c.a, next, o + end as I))
               } else {
                  (state(c.a, l, o), state(c.b, next, 6 + o + end as I - c.end as I))
               };
               e.push(Arc {
                  way: Way { a, b: h, end, vital: true },
                  y: r.y.map(|x| project(x as I, d)),
               });
               tag.push((j, o));
            }
         }
         Walk { p: Pulse { n: n / 2 * b.pulse.n * 6, e }, tag }
      });
      Track { port, w, note, via }
   }
}

impl<const N: I> Walk<N> {
   fn retain(&mut self, ok: &[bool]) {
      flags(&mut self.p.e, ok);
      flags(&mut self.tag, ok);
   }
   fn trim(&mut self, live: &mut [bool]) {
      let ok: Vec<_> = self.p.e.iter().map(|e| e.y.iter().all(|&i| live[i as I])).collect();
      self.retain(&ok);
      let mut f = vec![false; self.p.n];
      let mut b = f.clone();
      for e in &self.p.e {
         let c = e.way;
         if c.end && c.vital {
            f[c.b] = true;
            b[c.a] = true;
         }
      }
      loop {
         let mut more = false;
         for e in &self.p.e {
            let c = e.way;
            more |= f[c.a] & !f[c.b];
            f[c.b] |= f[c.a];
         }
         if !more { break; }
      }
      loop {
         let mut more = false;
         for e in self.p.e.iter().rev() {
            let c = e.way;
            more |= b[c.b] & !b[c.a];
            b[c.a] |= b[c.b];
         }
         if !more { break; }
      }
      self.retain(&self.p.e.iter().map(|e| f[e.way.a] & b[e.way.b]).collect::<Vec<_>>());
      live.fill(false);
      for e in &self.p.e { for &i in &e.y { live[i as I] = true; } }
   }
}

struct Sweep {
   n: I,
   old: Vec<I>,
   z: Vec<Zone>,
   path: Walk<1>,
   tracks: Vec<Track>,
}
fn serial<A: Ord>(n: I, z: &[Zone], lr: impl Fn(I) -> (A, A)) -> Pulse<1> {
   let mut m = BTreeMap::new();

   let mut e = vec_n(z.len(), |i| {
      let x = z[i];
      let (l, r) = lr(i);
      let a = intern(&mut m, (x.start(), l));
      let b = intern(&mut m, (x.next(n), r));
      Arc { way: Way { a, b, end: x.end(n), vital: x.slot == 0 }, y: [short(i)] }
   });
   e.sort_unstable_by_key(|r| (r.way, r.y));
   Pulse { n: m.len(), e }
}

impl Sweep {
   fn trim(&mut self, vs: &[Voice], mut live: Vec<bool>) -> Vec<I> {
      let mut was = I::MAX;
      loop {
         self.path.trim(&mut live);
         for t in &mut self.tracks {
            if let Some(w) = &mut t.w {
               let mut q = vec![false; t.note.len()];
               for (i, &x) in t.via.iter().enumerate() { q[x] |= live[i]; }
               w.trim(&mut q);
               for (i, &x) in t.via.iter().enumerate() { live[i] &= q[x]; }
            }
         }
         let num = live.iter().filter(|&&x| x).count();
         if num == was { break; }
         was = num;
      }
      let mut saw = vec![false; 6 * self.n];
      for (&z, &x) in self.z.iter().zip(&live) { saw[z.index()] |= x; }
      let feasible = !saw.contains(&false)
         && self.tracks.iter().all(|t| {
            let v = &vs[t.port.i];
            let mut hit = 0;
            for (&x, &ok) in t.via.iter().zip(&live) { if ok { hit |= v.dot[t.note[x].p]; } }
            hit == (1 << v.n) - 1
         });

      if !feasible {
         live.fill(false);
         self.path.trim(&mut live);
         for t in &mut self.tracks {
            if let Some(w) = &mut t.w {
               w.p.e.clear();
               w.tag.clear();
            }
         }
      }
      let ix = self.path.p.shrink(self.z.len());
      self.path.p.states();
      for t in &mut self.tracks {
         if let Some(w) = &mut t.w { w.p.states(); }
         t.via = select(&t.via, &ix);
      }
      self.old = select(&self.old, &ix);
      self.z = select(&self.z, &ix);
      ix
   }
}
// relation limit by voice. For row Note x, gap h(slot x, slot y, k)=(13-2*xs+2*ys-k)%12. memo per p,d=2*xs+k. support if voice gap.

impl Track {
   fn dyads(&self, v: &Voice, h: &mut Relation) {
      let g = self.port.g;
      for (j, m) in h.batch.iter_mut().enumerate() {
         let mut ok = vec![[Set::ZERO; 12]; v.a.ps.len() + 1];
         let mut cols = vec![Set::ZERO; self.note.len()];
         for (i, &x) in self.via[j * B..].iter().take(B).enumerate() { cols[x].add(i); }
         for (&c, y) in cols.iter().zip(&self.note) {
            if c.any() {
               for (&p, z) in v.a.ps.iter().zip(&mut ok[1..]) {
                  for d in bits(v.a.gaps(p, y.p) as u64) {
                     let b = (13 + 2 * y.z.slot - g.gap(d)) % 12;
                     z[b] = z[b] | c;
                  }
               }
            }
         }
         for (w, &x) in m.iter_mut().zip(&self.via) {
            let Note { z, p } = self.note[x];
            let t = &ok[v.a.ord[p]];
            for k in 0..3 { w[k] = w[k] & t[(2 * z.slot + k) % 12]; }
         }
      }
   }
   fn press(&mut self, v: &Voice, z: &[Zone], h: &mut Relation) {
      let mut saw = vec![0u8; self.w.as_ref().map_or(0, |w| w.p.e.len())];
      for (j, m) in h.batch.iter_mut().enumerate() {
         let mut d = vec![Block::default(); self.note.len()];
         for (b, &x) in m.iter().zip(&self.via) { for k in 0..3 { d[x][k] = d[x][k] | b[k]; } }

         if let Some(w) = &self.w {
            let mut slots = [Set::ZERO; 6];
            for (i, y) in z[j * B..].iter().take(B).enumerate() { slots[y.slot].add(i); }
            w.p.test(&mut d, |e, s| {
               if s[EQ].any() && saw[e] != 63 {
                  for i in 0..6 { saw[e] |= ((slots[i] & s[EQ]).any() as u8) << i; }
               }
            });
         }
         let mut hit = vec![Set::ZERO; v.n];
         for (b, y) in d.iter().zip(&self.note) {
            let a = b[0] | b[1] | b[2];
            for i in bits(v.dot[y.p] as u64) { hit[i] = hit[i] | a; }
         }
         let keep = hit.into_iter().fold(Set::ONE, |a, x| a & x);
         for (b, &x) in m.iter_mut().zip(&self.via) { for k in 0..3 { b[k] = b[k] & d[x][k] & keep; } }
      }
      if let Some(w) = &mut self.w { w.retain(&saw.iter().map(|&x| x == 63).collect::<Vec<_>>()); }
   }
}
impl Sweep {
   fn turn(&mut self, vs: &[Voice], rounds: I, init: impl FnOnce(&[I]) -> Relation) -> Relation {
      self.trim(vs, vec![true; self.z.len()]);
      let mut h = init(&self.old);
      for t in &self.tracks { t.dyads(&vs[t.port.i], &mut h); }
      for _ in 0..rounds {
         if h.n == 0 { break; }
         for m in &mut h.batch { self.path.p.test(m, |_, _| ()); }
         for t in &mut self.tracks { t.press(&vs[t.port.i], &self.z, &mut h); }
         h.meet();
         let ix = self.trim(vs, vec_n(h.n, |x| h.get(x, x, EQ)));
         if ix.len() < h.n { h = h.restrict(&ix); }
      }
      h
   }
}

// vote each staff arc and slot if axis occurs as pivot
use std::sync::atomic::AtomicU8;
struct Echo(Vec<Vec<AtomicU8>>);
impl Echo {
   fn new(vs: &[Voice]) -> Self {
      Echo(
         vs.iter()
            .map(|v| vec_n(v.sheet.as_ref().map_or(0, |b| b.pulse.e.len()), |_| AtomicU8::new(0)))
            .collect(),
      )
   }
   fn ring(&self, t: &Track, r: I) {
      if let Some(w) = &t.w {
         let row = &self.0[t.port.i];
         for (e, &(j, o)) in w.p.e.iter().zip(&w.tag) {
            if e.way.end {
               // slot i with o+sign*i = 3*r
               let i = t.port.g.gap(3 * r + 6 - o) % 6;
               row[j].fetch_or(1 << i, Relaxed);
            }
         }
      }
   }
   fn hear(&self, vs: &mut [Voice], test: &[bool]) {
      par(
         vs,
         || (),
         |_, i, v| {
            if let Some(b) = &mut v.sheet {
               let mut m = self.0[i].iter();
               b.pulse.e.retain(|e| {
                  let a = m.next().unwrap().load(Relaxed);
                  (0..6).all(|j| {
                     let p = pipe(v.t, b.c[e.y[j] as I].p);
                     !p.on() || !test[p.id] || a >> j & 1 != 0
                  })
               });
            }
         },
      );
   }
}

impl Link {
   fn trial(
      &mut self,
      s: &Stage,
      sides: &[I],
      vs: &[Voice],
      rounds: I,
      vote: &mut Relation,
      echo: &Echo,
   ) {
      let sp = s.sp();
      let old: Vec<_> = self.row.iter().collect();
      let z: Vec<_> =
         old.iter().map(|&x| Zone { layer: s.y[x].end() as I, slot: s.y[x].slot() }).collect();
      let path = Walk {
         p: serial(2, &z, |i| {
            let y = s.y[old[i]];
            let (p, q) = (pipe(sp[0].t, y.q[0]), pipe(sp[1].t, y.q[1]));
            ((p.l, q.l), (p.r, q.r))
         }),
         tag: vec![],
      };
      let tracks = sides
         .iter()
         .map(|&r| {
            let p = self.p[r];
            let v = &vs[p.i];
            Track::new(
               v,
               p,
               2,
               old.iter().zip(&z).map(|(&x, &z)| Note { z, p: p.g.p(v.t, s.y[x].q[r]) }),
            )
         })
         .collect();
      let mut w = Sweep { n: 2, old, z, path, tracks };
      let h = w.turn(vs, rounds, |ix| s.h.gather(ix));

      vote.deposit(&h, &w.old.iter().copied().enumerate().collect::<Vec<_>>());
      self.row.clear();
      for &x in &w.old { self.row.add(x); }
      for (t, &r) in w.tracks.iter().zip(sides) { echo.ring(t, r); }
   }
}
impl Choir {
   fn trial(&mut self, vs: &[Voice], rounds: I, echo: &Echo) {
      for l in &mut self.l {
         let d = &l.sides;
         let s = &self.s;
         let queue = std::sync::Mutex::new(l.v.iter_mut());
         let reducer = std::sync::Mutex::new(Relation::new(s.y.len()));

         std::thread::scope(|pool| {
            for _ in 0..JOBS {
               pool.spawn(|| {
                  let mut v = Relation::new(s.y.len());
                  loop {
                     let opt = queue.lock().unwrap().next();
                     if let Some(k) = opt {
                        k.trial(s, d, vs, rounds, &mut v, echo);
                     } else {
                        break;
                     }
                  }
                  reducer.lock().unwrap().or(&v);
               });
            }
         });
         self.s.h = reducer.into_inner().unwrap();
      }
      self.tidy();
   }
}
impl Band {
   fn trial(&mut self, wants: impl Fn(I) -> bool, rounds: I) {
      let echo = Echo::new(&self.vs);
      let which = vec_n(book().sp.len(), wants);
      for c in &mut self.c {
         if which[c.s.id] && !c.s.y.is_empty() { c.trial(&self.vs, rounds, &echo); }
      }
      echo.hear(&mut self.vs, &which);
   }
}
