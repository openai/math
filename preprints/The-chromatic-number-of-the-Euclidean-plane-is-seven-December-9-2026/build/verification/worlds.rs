#[derive(Clone, Copy)]
struct Song {
   tune: Tune,
   cross: u16,
   saw: u16,
}
#[derive(Clone)]
struct Nfa {
   src: I,
   out: Vec<Vec<(I, Song)>>,
   end: Vec<bool>,
}
impl Nfa {
   fn base(h: &Harp) -> Self {
      let t = h.t;
      let m = if t == D { 2 } else { 5 };
      let mut y = [0; 64];
      for i in 0..m { y[color_at(t, i) | color_at(t, i + 2)] = 1 << i; }
      let out = vec_n(h.node.len(), |i| {
         let saw = h.node[i].x.iter().fold(0, |s, &p| s | y[pipe(t, p).l]);
         h.out[i].iter().map(|e| (e.dst as I, Song { tune: e.tune, cross: e.crossed, saw })).collect()
      });
      Nfa { src: 0, end: vec![false; out.len()], out }
   }
   fn times(
      &self,
      n: I,
      end: impl Fn(I) -> bool,
      step: impl Fn(I, &mut Song) -> Option<I>,
   ) -> Option<Nfa> {
      let mut p = Nfa { src: 0, out: vec![], end: vec![] };
      let mut q = vec![(self.src, 0)];
      let mut id = vec![I::MAX; n * self.out.len()];
      id[n * self.src] = 0;
      while q.len() > p.out.len() {
         let (u, x) = q[p.out.len()];
         p.end.push(self.end[u] && end(x));
         let mut l = vec![];
         for &(v, mut a) in &self.out[u] {
            if let Some(y) = step(x, &mut a) {
               assert!(y < n);
               let j = &mut id[v * n + y];
               if *j == I::MAX {
                  *j = q.len();
                  q.push((v, y));
               }
               l.push((*j, a));
            }
         }
         p.out.push(l);
      }

      let mut yes = p.end.clone();
      loop {
         let mut grew = false;
         for u in (0..yes.len()).rev() {
            if !yes[u] && p.out[u].iter().any(|e| yes[e.0]) {
               yes[u] = true;
               grew = true;
            }
         }
         if !grew { break; }
      }
      if !yes[0] { return None; }
      let mut r = Nfa { src: 0, out: vec![], end: vec![] };
      for (u, l) in p.out.into_iter().enumerate() {
         if yes[u] {
            id[u] = r.out.len();
            r.out.push(l);
            r.end.push(p.end[u]);
         }
      }
      for l in &mut r.out {
         l.retain_mut(|e| {
            if yes[e.0] {
               e.0 = id[e.0];
               true
            } else {
               false
            }
         });
      }
      Some(r)
   }
   fn anchor(&mut self, h: &Harp, i: I, a: &Table) -> Option<Nfa> {
      // compatibility each slot with all quiet at cut
      let ok = vec_n(6, |j| {
         (0..h.note.len())
            .map(|q| {
               h.node[i].x.iter().enumerate().all(|(k, &p)| a[p][(2 * j + 13 - 2 * k) % 12].get(q))
            })
            .collect::<Vec<_>>()
      });
      self.src = i;
      self.end.fill(false);
      self.end[i] = true;
      let n = 1 << (4 + h.t);
      let p = self.times(
         n,
         |x| x == n - 1,
         |x, e| {
            let c = e.cross as I;
            if c & x != 0 { return None; }
            e.tune.rotate_left(x & 1);
            (0..6).all(|j| ok[j][e.tune[j] as I]).then_some(c | x)
         },
      )?;
      let seen = |x: I| x.count_ones() >= if h.t == D { 2 } else { 4 };
      p.times(32, seen, |x, e| {
         let y = x | (e.saw as I);
         Some(if seen(y) { 31 } else { y })
      })
   }
}

struct Branch {
   a: I,
   b: I,
   cost: Vec<I>,
}
fn branches(h: &Harp, c: &Charge, j: I) -> Vec<Branch> {
   let mut v = vec![];
   for (a, b) in [(10, 0), (0, 10), (1, 1), (1, 2), (2, 1), (2, 2)] {
      let cost: Vec<I> = (0..h.note.len())
         .map(|p| {
            {
               let ok = |k: I, x: I| x == 10 || c.max[p][k] >= x && c.yes[p][k] <= x;
               if ok(j, a) && ok(j + 1, b) {
                  return if a + b == 10 { 0 } else { c.yes[p][j] + 16 * c.yes[p][j + 1] };
               }
            }
            256
         })
         .collect();
      if a + b == 10 || cost.contains(&1) && cost.contains(&16) || cost.contains(&17) {
         v.push(Branch { a: a % 10, b: b % 10, cost }); // free choice needs metadata
      }
   }
   v
}
fn descend(p: &Nfa, l: &[Vec<Branch>], j: I, free: I, f: &mut impl FnMut(&Nfa, I)) {
   let Some(v) = l.get(j) else { return f(p, free); };
   for (i, z) in v.iter().enumerate() {
      let end = z.a + 4 * z.b;
      let step = |x: I, e: &mut Song| {
         let y = x % 4 + (x / 4) * 16 + e.tune.iter().map(|&n| z.cost[n as I]).sum::<I>();
         (y % 16 <= z.a && y / 16 <= z.b).then_some(y % 16 + y / 16 * 4)
      };
      if let Some(q) = p.times(end + 1, |x| x == end, step) {
         descend(&q, l, j + 1, if i < 2 { free | (1 << (2 * j + i)) } else { free }, f);
      }
   }
}

fn thin(h: &Harp, p: &mut Nfa) {
   let l: Vec<_> = h.note.iter().map(|n| short(n.l)).collect();
   let r: Vec<_> = h.note.iter().map(|n| short(n.r)).collect();
   let d: HashMap<_, _> = p
      .out
      .iter()
      .enumerate()
      .flat_map(|(i, out)| out.iter().map(move |&(j, e)| ((i, e.tune, e.cross), j)))
      .collect();
   for (i, out) in p.out.iter_mut().enumerate() {
      out.retain(|&(j, e)| {
         let mut m = e.cross << 6;
         for k in 0..6 {
            let x = e.tune[k];
            if l[x as I] != x || r[x as I] != x { m |= 1 << k; }
         }
         let mut f = m;
         while f != 0 {
            if f != m {
               let mut a = e.tune;
               let mut b = e.tune;
               for k in 0..6 {
                  if f >> k & 1 != 0 {
                     b[k] = r[b[k] as I];
                  } else {
                     a[k] = l[a[k] as I];
                  }
               }
               let c = f >> 6;
               b.rotate_right((c & 1) as I);
               if let Some(&w) = d.get(&(i, a, c)) {
                  if d.get(&(w, b, e.cross ^ c)) == Some(&j) { return false; }
               }
            }
            f = (f - 1) & m;
         }
         true
      });
   }
}

fn toll(k: &Ink, free: I, t: &Tune) -> Places {
   let mut p = Places::ZERO;
   for (j, &x) in t.iter().enumerate() {
      for &a in &k.mark[x as I] { if free >> k.lane[a] & 1 == 0 { p.add(k, a, j); } }
   }
   p
}

fn generate(p: &Nfa, k: &Ink, free: I) -> Vec<Places> {
   // SCC, source reaches all
   fn go(p: &Nfa, u: I, seen: &mut [bool], v: &mut Vec<I>) {
      if !seen[u] {
         seen[u] = true;
         for &(w, _) in &p.out[u] { go(p, w, seen, v); }
         v.push(u);
      }
   }
   let n = p.out.len();
   let mut order = vec![];
   go(p, p.src, &mut vec![false; n], &mut order);
   let mut pred = vec![vec![]; n];
   for u in 0..n { for e in &p.out[u] { pred[e.0].push(u); } }
   let mut id = vec![I::MAX; n];
   let mut parts = vec![];
   while let Some(u) = order.pop() {
      if id[u] != I::MAX { continue; }
      id[u] = parts.len();
      let mut q = vec![u];
      let mut j = 0;
      while j < q.len() {
         for &x in &pred[q[j]] {
            if id[x] == I::MAX {
               id[x] = parts.len();
               q.push(x);
            }
         }
         j += 1;
      }
      parts.push(q);
   }
   let mut suffix: Vec<Vec<Places>> = vec![vec![]; parts.len()];
   for i in (0..parts.len()).rev() {
      let mut a = vec![];
      let mut exits = vec![];
      for &u in &parts[i] {
         if p.end[u] { a.push(Places::ZERO); }
         for &(v, e) in &p.out[u] {
            let y = toll(k, free, &e.tune);
            if id[v] == i {
               assert!(y == Places::ZERO);
            } else {
               assert!(id[v] > i);
               exits.push((id[v], y));
            }
         }
      }
      unique(&mut exits);
      for (j, y) in exits { a.extend(suffix[j].iter().map(|&z| y.plus(z))); }
      unique(&mut a);
      suffix[i] = a;
   }
   std::mem::take(&mut suffix[id[p.src]])
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct World {
   cut: I,
   p: Places,
}
struct Page {
   pf: Profile,
   w: Vec<World>,
}
struct Lyre {
   h: Harp,
   k: Ink,
   c: Charge,
}
impl Lyre {
   fn new(s: &Source, t: I) -> Self {
      let h = Harp::new(t, &s.pair[t]);
      let k = Ink::new(&h);
      let c = Charge::init(t, &s.rays());
      Lyre { h, k, c }
   }
   fn pages(&self, a: &Table) -> Vec<Page> {
      let Lyre { h, k, c } = self;
      let mut base = Nfa::base(h);
      thin(h, &mut base);
      let v: Vec<_> = ty(h.t).sym.iter().map(|&g| Turn::new(h, k, g)).collect();
      let l = vec_n(c.n / 2, |i| branches(h, c, 2 * i));
      let mut jobs: Vec<_> =
         (0..h.node.len()).rev().filter(|&i| v.iter().all(|g| g.node[i] >= i)).collect();

      let shards = par(
         &mut jobs,
         || base.clone(),
         |d, _, &mut i| {
            let mut src = HashMap::new();
            if let Some(p) = d.anchor(h, i, a) {
               descend(&p, &l, 0, 0, &mut |q, free| {
                  for p in generate(q, k, free) {
                     src.entry(Profile { free, total: p.erase() }).or_insert_with(Vec::new).push(p);
                  }
               });
            }
            let mut out = HashMap::new();
            for (pf, xs) in src {
               let tr: Vec<_> = v.iter().map(|g| g.profile(k, &pf)).collect();
               let min = tr.iter().min().unwrap();
               for (g, p) in v.iter().zip(&tr) {
                  if p == min {
                     let z = out.entry(*p).or_insert_with(Vec::new);
                     for x in &xs { z.push(World { cut: g.node[i], p: g.places(k, x, i) }); }
                  }
               }
            }
            out
         },
      );
      let mut all = BTreeMap::new();
      for d in shards { for (p, z) in d { all.entry(p).or_insert_with(Vec::new).extend(z) } }
      all.into_iter()
         .map(|(pf, mut w)| {
            unique(&mut w);
            Page { pf, w }
         })
         .collect()
   }
}
