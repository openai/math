fn transpose(a: &mut [u64; 64]) {
   let mut mask = (1u64 << 32) - 1;
   let mut d = 32;
   while d > 0 {
      for j in (0..64).step_by(2 * d) {
         for i in j..j + d {
            let t = ((a[i] >> d) ^ a[i + d]) & mask;
            a[i] ^= t << d;
            a[i + d] ^= t;
         }
      }
      d /= 2;
      mask ^= mask << d;
   }
}

// relation: row x, col y supported x earlier/equal/later
const PRE: I = 0;
const EQ: I = 1;
const POST: I = 2;
type Block = [Set; 3];
#[derive(Clone)]
struct Relation {
   n: I,
   batch: Vec<Vec<Block>>,
}
impl Relation {
   fn new(n: I) -> Self { Self { n, batch: vec![vec![Block::default(); n]; n.div_ceil(B)] } }
   fn get(&self, x: I, y: I, k: I) -> bool { self.batch[y / B][x][k].get(y % B) }
   fn add(&mut self, x: I, y: I, k: I) { self.batch[y / B][x][k].add(y % B); }
   fn del(&mut self, x: I, y: I, k: I) { self.batch[y / B][x][k].del(y % B); }

   fn meet(&mut self) {
      let n = self.n;
      for k in 0..3 {
         for x in (0..n).step_by(64) {
            for y in (0..n).step_by(64) {
               let mut a = [0; 64];
               for i in x..n.min(x + 64) { a[i - x] = self.batch[y / B][i][k].0[y % B / 64]; }
               transpose(&mut a);
               for j in y..n.min(y + 64) { self.batch[x / B][j][2 - k].0[x % B / 64] &= a[j - y]; }
            }
         }
      }
   }
   fn restrict(&self, old: &[I]) -> Self {
      // use consecutive runs within words
      let mut c = Self::new(old.len());
      let mut x = 0;
      while x < old.len() {
         let i = old[x];
         let mut k = 1;
         while x + k < old.len() && k < 64 - i % 64 && k < 64 - x % 64 && old[x + k] == i + k { k += 1; }
         let mask = u64::MAX >> (64 - k);
         let to = &mut c.batch[x / B];
         let fr = &self.batch[i / B];
         for (w, &y) in to.iter_mut().zip(old) {
            for j in 0..3 {
               w[j].0[x % B / 64] |= ((fr[y][j].0[i % B / 64] >> (i % 64)) & mask) << (x % 64);
            }
         }
         x += k;
      }
      c
   }
}

struct Edge {
   a: I,
   b: I,
   w: Set,
}
fn flood(f: &mut [Set], t: &mut [Set], e: &[Edge]) {
   loop {
      let mut grow = Set::ZERO;
      for &Edge { a, b, w } in e {
         let x = f[b];
         f[b] = x | (w & f[a]);
         grow = grow | (x ^ f[b]);
      }
      if !grow.any() { break; }
   }
   loop {
      let mut grow = Set::ZERO;
      for &Edge { a, b, w } in e.iter().rev() {
         let x = t[a];
         t[a] = x | (w & t[b]);
         grow = grow | (x ^ t[a]);
      }
      if !grow.any() { break; }
   }
}

#[derive(Clone, Copy, PartialOrd, Ord, PartialEq, Eq)]
struct Way {
   a: I,
   b: I,
   end: bool,
   vital: bool,
}
#[derive(Clone, Copy)]
struct Arc<const N: I> {
   way: Way,
   y: [u16; N],
}
#[derive(Clone)]
struct Pulse<const N: I> {
   n: I,
   e: Vec<Arc<N>>,
}
impl Way {
   fn src(self, k: I) -> I { 2 * self.a + k / 2 }
   fn dst(self, k: I) -> I { 2 * self.b + if self.end { 0 } else { (k + 1) / 2 } }
}
impl<const N: I> Pulse<N> {
   fn test(&self, m: &mut Vec<Block>, mut outcome: impl FnMut(I, Block)) {
      let read = |r: &Arc<N>| {
         let mut z = m[r.y[0] as I];
         for i in 1..N { for k in 0..3 { z[k] = z[k] & m[r.y[i] as I][k]; } }
         if r.way.end { z[PRE] = Set::ZERO; }
         z
      };
      let mut f = vec![Set::ZERO; 2 * self.n];
      let mut b = f.clone();
      let mut e = Vec::with_capacity(self.e.len());

      for chunk in self.e.chunk_by(|a, b| a.way == b.way) {
         let c = chunk[0].way;
         let mut total = Block::default();
         for r in chunk {
            let z = read(r);
            for k in 0..3 { total[k] = total[k] | z[k]; }
         }
         for (k, w) in total.into_iter().enumerate() {
            if w.any() {
               let (x, y) = (c.src(k), c.dst(k));
               if k == EQ && c.vital {
                  f[y] = f[y] | w;
                  b[x] = b[x] | w;
               } else {
                  e.push(Edge { a: x, b: y, w });
               }
            }
         }
      }
      flood(&mut f, &mut b, &e);
      let mut v = vec![Block::default(); m.len()];
      for (i, r) in self.e.iter().enumerate() {
         let mut z = read(r);
         for k in 0..3 { z[k] = z[k] & f[r.way.src(k)] & b[r.way.dst(k)]; }
         outcome(i, z);
         if (z[0] | z[1] | z[2]).any() {
            for &y in &r.y {
               let a = &mut v[y as I];
               for k in 0..3 { a[k] = a[k] | z[k]; }
            }
         }
      }
      *m = v;
   }
   fn shrink(&mut self, n: I) -> Vec<I> {
      let mut id = vec![0; n];
      for r in &self.e { for &y in &r.y { id[y as I] = 1; } }
      let old = index_kept(&mut id);
      for r in &mut self.e { for y in &mut r.y { *y = short(id[*y as I]); } }
      old
   }
   fn states(&mut self) -> Vec<I> {
      let mut id = vec![0; self.n];
      for r in &self.e {
         id[r.way.a] = 1;
         id[r.way.b] = 1;
      }
      let old = index_kept(&mut id);
      for r in &mut self.e {
         r.way.a = id[r.way.a];
         r.way.b = id[r.way.b];
      }
      self.n = old.len();
      old
   }
}

impl Relation {
   // add transpose along correspondence (from,to)
   fn deposit(&mut self, r: &Relation, m: &[(I, I)]) {
      for w in m.chunk_by(|a, b| a.0 / 64 == b.0 / 64) {
         let c = w[0].0;
         for v in m.chunk_by(|a, b| a.1 / 64 == b.1 / 64) {
            let d = v[0].1;
            for k in 0..3 {
               let mut a = [0; 64];
               for &(i, x) in v { a[x % 64] |= r.batch[c / B][i][k].0[c % B / 64]; }
               transpose(&mut a);
               for &(j, y) in w { self.batch[d / B][y][2 - k].0[d % B / 64] |= a[j % 64]; }
            }
         }
      }
   }
   fn gather(&self, old: &[I]) -> Relation {
      let mut v = Relation::new(old.len());
      v.deposit(self, &old.iter().copied().zip(0..).collect::<Vec<_>>());
      v
   }
   fn or(&mut self, r: &Relation) {
      for (a, b) in self.batch.iter_mut().flatten().flatten().zip(r.batch.iter().flatten().flatten()) {
         *a = *a | *b;
      }
   }
}

fn gap(x: I, y: I, k: I) -> I { (13 + 2 * y - 2 * x - k) % 12 }
