fn payspair(c: Corner) -> bool {
   let t = c.t;
   t < 2 && (0..icons(t)).any(|i| pay(t, pipe(t, c.p[0]), i) && pay(t, pipe(t, c.p[1]), i ^ 1))
}

fn bright(s: &Square) -> bool {
   let mut yes = false;
   s.each(|u, c, _| {
      if payspair(c) && s.corner(u ^ 1).t == T && s.corner(u ^ 2).t == T { yes = true; }
   });
   yes
}

type Wanted = BTreeMap<I, Bag<Ray>>;
impl Band {
   fn pickfork(&mut self, want: &mut Wanted) {
      let mut mask: Vec<_> = self.c.iter().map(|c| vec![false; c.s.y.len()]).collect();
      for &i in &self.sq {
         if book().sq[i].c.iter().flatten().any(|&c| payspair(c)) {
            for s in self.shapes(i) { for e in &s.e { for m in &e.v { mask[e.id][m.x] = true; } } }
         }
      }
      for (i, v) in mask.into_iter().enumerate() {
         let j = self.c.len();
         let c = &mut self.c[i];
         if c.joined() || !v.contains(&true) { continue; }
         let mut d = c.clone();
         want.insert(j, (0..v.len()).filter_map(|x| v[x].then_some(c.s.y[x])).collect());
         for l in &mut c.l { for k in &mut l.v { k.row.filter(|x| !v[x]); } }
         c.tidy();

         d.tie(&self.vs, I::MAX);
         self.c.push(d);
      }
      self.must(want);
   }
   fn must(&mut self, want: &Wanted) {
      for (&i, m) in want {
         let c = &mut self.c[i];
         let y: Vec<_> = c.s.y.iter().map(|p| m.contains(p)).collect();
         c.l[0].v.retain(|k| k.row.iter().any(|x| y[x]));
         c.tidy();
      }
   }
}

fn start() -> Band {
   let mut s = tables();
   println!("{} squares", s.sel.len());
   let mut m = from_fn(|t| {
      let l = Lyre::new(&s, t);
      let pages = l.pages(&s.pair[t]);
      println!("type {t}: {} pages", pages.len());
      let v = develop(&l, &s, pages);
      println!("{} sheets", v.len());
      v
   });
   for _ in 0..2 { s = cascade(s, &mut m); }
   s = reflect(s, &m);
   let mut b = Band::new(&s, m);
   b.receive();
   b.play();
   b.receive();
   b
}

fn report(b: &Band) {
   let mut v = [0usize; 4];
   for a in &b.vs { if a.live() { v[a.t] += 1; } }
   println!("{:?}, {} squares", v, b.sq.len());
}

fn solve() -> Band {
   let mut b = start();
   report(&b);
   let mut want = Wanted::new();
   for stage in [
      "ikqiqkiqk",
      "dqiqkaqiqk",
      "Dqiqiqkjiqiqiqiqk",
      "fiqiqkaqi",
      "daqiqkaqiK",
      "0aqiqkaqiK",
      "UaqOiqiqkuu",
      "Aaqiqiqku",
      "Baqiqik",
      "DiqiBqik",
      "1aqiBqik",
      "3aqiqiBiqk",
      "Gaqiqk",
      "DqiGiqik",
      "7aqiGiqk",
      "DqiGqi8aqiGqik",
      "taqiqiGqiqk",
      "7iqiGqik",
   ] {
      for op in stage.chars() {
         match op {
            'a' | 'i' => b.ac(|c| op == 'a' || (c.s.id != 27 && c.s.id != 29)),
            'k' | 'K' => { b.tie(|_| 0); }
            'd' | 'D' => b.trial(|i| i != 29 && book().sp[i][1].t < T, if op == 'd' { 2 } else { 4 }),
            't' => b.trial(|_| true, 3),
            'q' => b.telescope(|_| false, 0),
            '0'..='9' => b.telescope(|s| bright(s.square()), op.to_digit(10).unwrap() as I),
            'O' | 'A' | 'B' => b.telescope(
               |s| !bright(s.square()) && s.square().c.iter().flatten().any(|&c| payspair(c)),
               match op {
                  'O' => 0,
                  'A' => 1,
                  _ => 4,
               },
            ),

            'G' => b.flare(),
            'j' => {
               b.tie(|i| {
                  let [x, y] = book().sp[i];
                  if i != 29 && (y.t < T || x.t == P) {
                     I::MAX
                  } else {
                     0
                  }
               });
            }
            'f' => {
               let i = b.c.len();
               b.fork(27);
               b.tie(|j| if j == i { I::MAX } else { 0 });
               b.receive();
            }
            'U' => b.pickfork(&mut want),
            'u' => b.must(&want),
            _ => panic!(),
         }
         if !"KjfUu".contains(op) {
            b.must(&want);
            b.play();
            b.receive();
         }
      }
      report(&b);
   }
   assert!(!b.vs.iter().any(|v| v.t == P && v.live()));
   b
}
