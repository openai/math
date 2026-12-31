#![forbid(unsafe_code)]

use std::io::{self, Read, Write};

type L = u32; // literal; low bit negates
type Id = u32;
const NONE: Id = !0;
const TAG: u32 = 1 << 31;
fn v(l: L) -> usize {
  (l >> 1) as usize
}

// CHECKER
enum End {
  Conflict(Id),
  Goal(usize),
  Both(L),
}

mod kernel {
  use super::*;
  pub struct Check {
    globals: Vec<bool>,
    goals: Vec<(L, L)>,
    arena: Vec<u32>, // repeating: (TAG | len), literals
    dead: Vec<bool>, // literal known false
    marks: Vec<u64>,
    stamp: u64,
  }

  impl Check {
    fn var(&mut self, g: bool) {
      self.globals.push(g);
      assert!(self.globals.len() <= (TAG / 2) as usize);
      self.dead.extend([false; 2]);
      self.marks.extend([0; 2]);
    }
    pub fn global(&self, l: L) -> bool {
      self.globals[v(l)]
    }
    fn goal(&mut self, h: L, w: L) {
      assert!(self.global(h) && v(w) < self.globals.len());
      self.goals.push((h, w));
    }
    fn add(&mut self, c: &[L]) -> Id {
      let i = self.arena.len();
      assert!(i < TAG as usize && c.len() < TAG as usize);
      self.arena.push(TAG + c.len() as u32);
      for &l in c {
        assert!(l < TAG);
        self.arena.push(l);
      }
      i as Id
    }
    #[inline]
    fn range(&self, i: Id) -> std::ops::Range<usize> {
      let n = self.arena[i as usize];
      assert!(n >= TAG);
      let a = i as usize + 1;
      a..a + ((n - TAG) as usize)
    }
    #[inline]
    pub fn get(&self, i: Id) -> &[L] {
      &self.arena[self.range(i)]
    }

    #[inline]
    pub fn swap(&mut self, i: Id, a: usize, b: usize) {
      let r = self.range(i);
      self.arena[r].swap(a, b);
    }
    fn marked(&self, l: L) -> bool {
      self.dead[l as usize] || self.marks[l as usize] == self.stamp
    }
    pub fn prove(&mut self, c: &[L], steps: &[(Id, L)], end: End) -> Id {
      self.stamp = self.stamp.checked_add(1).unwrap();
      for &l in c {
        self.marks[l as usize] = self.stamp;
      }
      for &(id, p) in steps.iter().rev() {
        for &l in self.get(id) {
          assert!(l == p || self.marked(l));
        }
        self.marks[(p ^ 1) as usize] = self.stamp;
      }
      match end {
        End::Conflict(id) => assert!(self.get(id).iter().all(|&l| self.marked(l))),
        End::Both(l) => assert!(self.marked(l) && self.marked(l ^ 1)),
        End::Goal(j) => {
          assert!(c.iter().all(|&l| self.global(l)));
          let (h, w) = self.goals[j];
          assert!(self.marked(h ^ 1) && self.marked(w));
        }
      }
      self.add(c)
    }
    pub fn unit(&mut self, id: Id, p: L) {
      for &l in self.get(id) {
        assert!(p == l || self.dead[l as usize]);
      }
      self.dead[(p ^ 1) as usize] = true;
    }
    pub fn goals(&self) -> &[(L, L)] {
      &self.goals
    }

    fn input(&mut self, c: &mut Vec<L>) -> Option<Id> {
      // remove known false and duplicates; can discard clauses freely
      self.stamp = self.stamp.checked_add(1).unwrap();
      let mut j = 0;
      for i in 0..c.len() {
        let l = c[i];
        if self.marked(l ^ 1) {
          return None;
        }
        if !self.marked(l) {
          self.marks[l as usize] = self.stamp;
          c[j] = l;
          j += 1;
        }
      }
      Some(self.add(&c[..j]))
    }
    pub fn compact(&mut self, keep: &mut Vec<(Id, i64)>) {
      let mut t = Vec::new();
      keep.retain_mut(|(id, _)| {
        let c = self.get(*id);
        if c.iter().any(|&l| self.dead[(l ^ 1) as usize]) {
          return false;
        }
        let i = t.len();
        assert!(i < TAG as usize);
        t.push(0);
        t.extend(c.iter().copied().filter(|&l| !self.dead[l as usize]));
        t[i] = TAG + (t.len() - 1 - i) as u32;
        *id = i as Id;
        true
      });
      self.arena = t;
    }
  }

  fn lit(i: i32) -> L {
    (i.unsigned_abs() - 1) * 2 + (i < 0) as L
  }
  fn signed(l: L) -> i32 {
    (v(l) + 1) as i32 * (1 - 2 * (l & 1) as i32)
  }
  pub fn ipc() {
    let (mut sin, mut sout) = (io::stdin().lock(), io::stdout().lock());
    let mut read = || {
      let mut b = [0; 4];
      sin.read_exact(&mut b).unwrap();
      i32::from_ne_bytes(b)
    };
    let mut k = Check {
      globals: vec![],
      goals: vec![],
      arena: vec![],
      dead: vec![],
      marks: vec![],
      stamp: 0,
    };
    let mut s = Solver::default();
    let mut c = Vec::new();

    loop {
      match read() {
        0 => break,
        1 => {
          if !s.sticky { s.jump(0); }
          for _ in 0..read() {
            let g = read() != 0;
            k.var(g);
            s.var(g, read());
          }
          for _ in 0..read() {
            k.goal(lit(read()), lit(read()));
            s.goal();
          }
          for _ in 0..read() {
            let i = read();
            if i != 0 {
              c.push(lit(i));
            } else {
              if let Some(id) = k.input(&mut c) {
                s.input(&mut k, id);
              }
              c.clear();
            }
          }
          assert!(c.is_empty());
        }
        2 => {
          let a: Vec<_> = (0..read()).map(|_| lit(read())).collect();
          let opts: Vec<_> = (0..read()).map(|_| read()).collect();
          let mut b = Vec::new();
          let yes = match s.solve(&mut k, &a, &opts) {
            Ok(id) => {
              for &l in k.get(id) {
                b.extend(signed(l).to_ne_bytes());
              }
              1i32
            }
            Err(bytes) => {
              b = bytes;
              0
            }
          };
          let n = i32::try_from(b.len()).unwrap();
          sout.write_all(&yes.to_ne_bytes()).unwrap();
          sout.write_all(&n.to_ne_bytes()).unwrap();
          sout.write_all(&b).unwrap();
          sout.flush().unwrap();
        }
        _ => panic!(),
      }
    }
  }
}

use kernel::Check;
fn main() {
  kernel::ipc()
}
// END CHECKER

#[derive(Default)]
struct Solver {
  sticky: bool,
  vars: Vec<Var>,
  activity: Vec<(i32, f64)>,
  required: [Vec<usize>; 2],
  heap: [Vec<usize>; 2],
  cursor: [usize; 2],
  val: Vec<i8>,
  trail: Vec<L>,
  level: usize,
  trail_next: usize,
  watch: Vec<Vec<(L, Id)>>,
  keep: Vec<(Id, i64)>,
  order: Vec<usize>, // goals
  empty: Option<Id>,
  steps: Vec<(Id, L)>,
  resolvent: Vec<L>,
  inc: f64,
  slow: f64,
  fast: f64,
  tick: u32,
  conflicts: i64,
  lifts: i64,
  decisions: i64,
  props: i64,
  probes: i64,
  clean: i64,
}
#[derive(Default)]
struct Var {
  level: usize,
  why: Id,
  sign: u8,
  seen: bool,
  pos: usize,
  class: usize,
  count: i32, // count within level; index by level-1
}
impl Solver {
  fn var(&mut self, g: bool, p: i32) {
    self.vars.push(Var { sign: 1, pos: usize::MAX, class: g as usize, ..Var::default() });
    self.val.extend([0; 2]);
    self.watch.extend([vec![], vec![]]);
    if p == 0 {
      self.required[g as usize].push(self.vars.len() - 1);
    }
    self.activity.push((p, 0.0));
    self.lift(self.vars.len() - 1);
  }
  fn goal(&mut self) {
    self.order.push(self.order.len());
  }
  fn lift(&mut self, x: usize) {
    let h = &mut self.heap[self.vars[x].class];
    let mut i = self.vars[x].pos;
    if i == usize::MAX {
      if self.activity[x].0 < 0 {
        return;
      }
      i = h.len();
      h.push(x);
    }
    while i > 0 {
      let y = h[(i - 1) / 2];
      if self.activity[y] >= self.activity[x] {
        break;
      }
      h[i] = y;
      self.vars[y].pos = i;
      i = (i - 1) / 2;
    }
    h[i] = x;
    self.vars[x].pos = i;
  }

  fn pick(&mut self, g: usize, threshold: f64) -> Option<usize> {
    let h = &mut self.heap[g];
    while let Some(&x) = h.first() {
      if self.val[2 * x] == 0 {
        if self.activity[x] < (0, self.inc * threshold) {
          return self.required[g].iter().copied().find(|&x| self.val[2 * x] == 0);
        }
        return Some(x);
      }
      self.vars[x].pos = usize::MAX;
      let y = h.pop().unwrap();
      if h.is_empty() {
        break;
      }
      let mut i = 0;
      while 2 * i + 1 < h.len() {
        let mut j = 2 * i + 1;
        if j + 1 < h.len() && self.activity[h[j + 1]] > self.activity[h[j]] {
          j += 1;
        }
        let z = h[j];
        if self.activity[z] <= self.activity[y] {
          break;
        }
        h[i] = z;
        self.vars[z].pos = i;
        i = j;
      }
      h[i] = y;
      self.vars[y].pos = i;
    }
    if threshold < 0.0 {
      while self.cursor[g] < self.vars.len() {
        let x = self.cursor[g];
        if self.vars[x].class == g && self.val[2 * x] == 0 {
          return Some(x);
        }
        self.cursor[g] += 1;
      }
    }
    None
  }
  #[inline]
  fn push(&mut self, k: &mut Check, p: L, why: Id) {
    let a = &mut self.vars[v(p)];
    a.level = self.level;
    a.why = why;
    a.sign = (p & 1) as u8;
    self.val[p as usize] = 1;
    self.val[(p ^ 1) as usize] = -1;
    self.trail.push(p);
    if self.level == 0 {
      k.unit(why, p);
    }
  }
  fn decide(&mut self, k: &mut Check, p: L) {
    self.decisions += 1;
    self.level += 1;
    self.push(k, p, NONE);
  }
  fn choose(&mut self, k: &mut Check, x: usize) {
    self.decide(k, (2 * x) as L + self.vars[x].sign as L);
  }

  fn jump(&mut self, lev: usize) {
    while let Some(&p) = self.trail.last() {
      let x = v(p);
      if self.vars[x].level <= lev {
        break;
      }
      self.val[2 * x] = 0;
      self.val[2 * x + 1] = 0;
      self.trail.pop();
      if self.vars[x].pos == usize::MAX {
        self.lift(x);
      }
      let i = &mut self.cursor[self.vars[x].class];
      *i = (*i).min(x);
    }
    self.trail_next = self.trail_next.min(self.trail.len());
    self.level = lev;
  }
  // Two watched literals; the first tuple entry is a blocking literal;
  // tag binary clauses to avoid arena access.
  fn link(w: &mut [Vec<(L, Id)>], k: &Check, id: Id) {
    let c = k.get(id);
    let h = id | if c.len() == 2 { TAG } else { 0 };
    w[(c[0] ^ 1) as usize].push((c[1], h));
    w[(c[1] ^ 1) as usize].push((c[0], h));
  }
  fn input(&mut self, k: &mut Check, id: Id) {
    let c = k.get(id);
    match c.len() {
      0 => self.empty = Some(id),
      1 => {
        let p = c[0];
        self.jump(0);
        self.push(k, p, id);
      }
      _ => {
        self.keep.push((id, i64::MAX));
        if self.level==0 { Self::link(&mut self.watch,k,id); return }
        let rank=|p:L| if self.val[p as usize]<0 {self.vars[v(p)].level} else {usize::MAX};
        for i in 0..2 {
          let c=k.get(id);
          let j=(i..c.len()).max_by_key(|&j|rank(c[j])).unwrap();
          k.swap(id,i,j);
        }
        let p=k.get(id)[0];
        let (a,b)=(rank(p),rank(k.get(id)[1]));
        Self::link(&mut self.watch,k,id);
        if a!=usize::MAX {
          self.derive(k,End::Conflict(id));
        } else if b!=usize::MAX && (self.val[p as usize]==0||self.vars[v(p)].level>b){
          self.jump(b);
          self.push(k,p,id);
        }
      }
    }
  }
  fn propagate(&mut self, k: &mut Check) -> Option<Id> {
    while self.trail_next < self.trail.len() {
      let p = self.trail[self.trail_next] as usize;
      self.trail_next += 1;
      self.props += 1;
      if self.watch[p].is_empty() {
        continue;
      }
      let mut w = std::mem::take(&mut self.watch[p]);
      let mut j = 0;
      for i in 0..w.len() {
        let (b, h) = w[i];
        let mut x = b;
        let mut t = self.val[b as usize];
        if t > 0 {
          w[j] = w[i];
          j += 1;
          continue;
        }

        if h < TAG {
          let c = k.get(h);
          let f = p as L ^ 1;
          x = c[0] ^ c[1] ^ f;
          t = self.val[x as usize];
          if x != b && t > 0 {
            w[j] = (x, h);
            j += 1;
            continue;
          }
          let mut a = 2;
          while a < c.len() && self.val[c[a] as usize] < 0 {
            a += 1;
          }
          if a < c.len() {
            self.watch[(c[a] ^ 1) as usize].push((x, h));
            let r = (c[1] == f) as usize;
            k.swap(h, a, r);
            continue;
          }
        }
        w[j] = (x, h);
        j += 1;
        let id = h & !TAG;
        if t < 0 {
          w.drain(j..i + 1);
          self.watch[p] = w;
          return Some(id);
        }
        self.push(k, x, id);
      }
      w.truncate(j);
      self.watch[p] = w;
    }
    None
  }
  // Multi-UIP learning. Explain falsity of literals by
  // reverse-trail traversal; optionally force globals, or decisions.
  fn mark(&mut self, x: usize, n: &mut i32) {
    let a = &mut self.vars[x];
    if !a.seen && a.level > 0 {
      a.seen = true;
      let l = a.level;
      self.vars[l - 1].count += 1;
      *n += 1;
    }
  }

  fn derive(&mut self, k: &mut Check, end: End) -> Id {
    let mut n = 0;
    let mut bump = true;
    self.resolvent.clear();
    self.steps.clear();
    match end {
      End::Conflict(id) => {
        for &p in k.get(id) {
          self.mark(v(p), &mut n);
        }
      }
      End::Goal(j) => {
        self.lifts += 1;
        let (h, w) = k.goals()[j];
        if self.val[h as usize] == 0 {
          self.resolvent.push(h ^ 1);
          bump = false;
        } else {
          self.mark(v(h), &mut n);
        }
        self.mark(v(w), &mut n);
      }
      End::Both(p) => {
        self.resolvent.push(p ^ 1);
        self.mark(v(p), &mut n);
        bump = false;
      }
    }
    let mut i = self.trail.len();
    while n > 0 {
      i -= 1;
      let p = self.trail[i];
      let x = v(p);
      let a = &mut self.vars[x];
      if !a.seen {
        continue;
      }
      a.seen = false;
      n -= 1;
      let (l, id) = (a.level, a.why);
      if bump {
        self.activity[x].0 = self.activity[x].0.max(0);
        self.activity[x].1 += self.inc;
        self.lift(x);
      }
      self.vars[l - 1].count -= 1;
      if self.vars[l - 1].count == 0
        && match end {
          End::Conflict(_) => true,
          End::Goal(_) => k.global(p),
          End::Both(_) => id == NONE,
        }
      {
        self.resolvent.push(p ^ 1);
      } else {
        self.steps.push((id, p));
        for &q in k.get(id) {
          if q != p {
            self.mark(v(q), &mut n);
          }
        }
      }
    }
    let size = self.resolvent.len();
    let report = matches!(end, End::Both(_));
    let id = k.prove(&self.resolvent, &self.steps, end);
    if report {
      return id;
    }

    if size == 0 {
      self.empty = Some(id);
    } else {
      let mut back = 0;
      if size >= 2 {
        Self::link(&mut self.watch, k, id);
        let exp = if size <= 2 {
          i64::MAX
        } else if size <= 5 {
          self.conflicts + 18_000
        } else {
          self.conflicts + 3500
        };
        self.keep.push((id, exp));
        back = self.vars[v(self.resolvent[1])].level;
      }
      self.jump(back);
      self.push(k, self.resolvent[0], id);
    }
    if bump {
      self.conflicts += 1;
      self.tick += 1;
      self.inc *= 1.025;
      if self.inc > 1e100 {
        for p in &mut self.activity {
          p.1 *= 1e-100;
        }
        self.inc *= 1e-100;
      }
      let r = 1.0 / self.conflicts as f64;
      self.fast += (size as f64 - self.fast) * r.max(0.03);
      self.slow += (size as f64 - self.slow) * r.max(0.001);
    }
    id
  }

  fn close(&mut self, k: &mut Check) -> bool {
    if let Some(id) = self.propagate(k) {
      self.derive(k, End::Conflict(id));
      false
    } else {
      true
    }
  }
  fn work(&self) -> i64 {
    self.conflicts + self.probes + self.decisions / 128
  }
  fn reduce(&mut self, k: &mut Check) {
    // after root propagation
    for w in &mut self.watch {
      w.clear();
    }
    self.keep.retain(|t| t.1 >= self.conflicts);
    k.compact(&mut self.keep);
    for &(id, _) in &self.keep {
      Self::link(&mut self.watch, k, id);
    }
    self.clean = self.conflicts + 8000;
  }

  fn scan(&mut self, k: &mut Check) -> bool {
    for i in 0..self.order.len() {
      let j = self.order[i];
      let (h, w) = k.goals()[j];
      if self.val[w as usize] < 0 && self.val[h as usize] >= 0 {
        if self.val[h as usize] > 0 {
          self.order[..=i].rotate_right(1);
        }
        self.derive(k, End::Goal(j));
        return false;
      }
    }
    true
  }
  fn probe(&mut self, k: &mut Check, base: usize, w: L, r: f64, stop: i64) -> bool {
    self.probes += 1;
    if self.val[w as usize] == 0 {
      self.decide(k, w);
    }
    loop {
      if self.close(k) {
        if let Some(x) = self.pick(0, r).or_else(|| self.pick(1, r)) {
          self.choose(k, x);
        } else {
          return true;
        }
      } else if self.level <= base || self.empty.is_some() {
        return false;
      } else if self.work() >= stop {
        self.jump(base);
        return false;
      }
    }
  }
  fn save(&self, b: &mut Vec<u8>, opt: &[i32]) {
    if opt.is_empty() {
      for t in self.val.chunks(2) {
        b.push((t[0] + 1) as u8);
      }
    } else {
      for &x in opt {
        b.push((self.val[2 * (x as usize - 1)] + 1) as u8);
      }
    }
  }

  fn solve(&mut self, k: &mut Check, a: &[L], opt: &[i32]) -> Result<Id, Vec<u8>> {
    if self.inc == 0.0 {
      self.inc = 1.0;
    }
    let mut l = 0;
    for &p in a {
      if self.val[p as usize] > 0 {
        let t = &self.vars[v(p)];
        if t.why == NONE && t.level == l + 1 {
          l += 1;
        }
      }
    }
    self.sticky = opt[1]<0;
    if !self.sticky { self.jump(l); }

    let stop = if opt[0] < 0 { i64::MAX } else { self.work() + i64::from(opt[0]) };
    let mut next = self.work();
    let mut b = vec![];
    let mut done = vec![false; self.order.len()];
    'search: loop {
      if let Some(id) = self.empty {
        return Ok(id);
      }
      if !self.close(k) {
        continue;
      }
      if opt[1] > 0 && self.work() >= next {
        eprintln!(
          "{} conf {} probes {} lifts {} dec {} prop {}",
          self.work(),
          self.conflicts,
          self.probes,
          self.lifts,
          self.decisions,
          self.props
        );
        next = self.work() + i64::from(opt[1]);
      }
      if self.conflicts >= self.clean {
        if self.level != 0 {
          self.jump(0);
          continue;
        }
        self.reduce(k);
      }
      if self.tick >= 80 && self.fast > self.slow * 1.12 {
        self.tick = 0;
        self.jump(0);
        continue;
      }
      for &p in a {
        if self.val[p as usize] < 0 {
          return Ok(self.derive(k, End::Both(p)));
        }
        if self.val[p as usize] == 0 {
          self.decide(k, p);
          if !self.close(k) {
            continue 'search;
          }
        }
      }
      if self.work() >= stop {
        return Err(vec![]);
      }
      for d in 0..=opt[2] + 1 {
        let last = d == opt[2] + 1;
        let r = match d {
          0 => opt[3] as f64 * 0.01,
          1 => 0.,
          _ => -1.,
        };
        while let Some(x) = self.pick(1, r) {
          if d == 0 && !self.scan(k) {
            continue 'search;
          }
          self.choose(k, x);
          if !self.close(k) {
            continue 'search;
          }
        }
        if !self.scan(k) {
          continue 'search;
        }

        let base = self.level;
        let mut n = 0;
        done.fill(false);
        if last {
          b.clear();
          self.save(&mut b, &opt[5..]); // base
        }
        for i in 0..self.order.len() {
          if !last && n >= opt[4] {
            break;
          }
          let j = self.order[i];
          let (h, w) = k.goals()[j];
          if self.val[h as usize] <= 0 || done[j] {
            continue;
          }
          n += 1;
          if !self.probe(k, base, w, r, stop) {
            self.order[..=i].rotate_right(1);
            continue 'search;
          }
          for &z in &self.order[i + 1..] {
            done[z] |= self.val[k.goals()[z].1 as usize] > 0;
          }
          if last {
            self.save(&mut b, &opt[5..]);
          }
          self.jump(base);
        }
      }
      return Err(b);
    }
  }
}
