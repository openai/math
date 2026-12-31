const NAR: Color = 10;
const WIDE: Color = 5;
const OUT: Color = 48;

fn tip(a: Pipe) -> bool { (a.l == NAR) != (a.r == NAR) }

fn knots(b: &Band) {
   let one = |x: Color| x.count_ones() == 1;

   for v in &b.vs {
      if v.t != D || !v.live() { continue; }
      assert_eq!(v.sheet.as_ref().unwrap().page.pf.free, 5);
      for &p in &v.a.ps {
         let a = pipe(D, p);
         if a.on() && a.t != D { assert!(NAR & !a.pal() != 0); }
         // no unit-separated active-DD angles (gap code 2) with first tip
         if a.t == D && tip(a) {
            for &q in &v.a.ps {
               if v.a.get(p, 2, q) || v.a.get(p, 10, q) { assert!(pipe(D, q).t != D); }
            }
         }
      }
   }

   for mut c in b.c.iter().cloned() {
      let sp = c.s.sp();
      if sp[0].t != D || sp[1].t != D || c.s.y.is_empty() { continue; }
      if !c.joined() { c.tie(&b.vs, I::MAX); }
      assert!(c.joined());
      for k in &c.l[0].v {
         for r in 0..2 {
            // preferred of side r; other side s
            let s = 1 - r;
            let h = |i: usize| k.p[i].g.mul(sp[i].g.inv()); // spine to preferred
            let g = h(r).mul(h(s).inv());
            let (n, w) = (g.color(NAR), g.color(WIDE));
            let p = k.p[r].pivot(sp[r]);
            let a = pipe(D, p);

            assert_eq!(tip(a), tip(pipe(D, k.p[s].pivot(sp[s]))));
            for d in [NAR, WIDE] { if d & !a.pal() == 0 { assert!(one(a.near & d)); } }
            // if free hit: neighbor is shaft
            if pay(D, a, 0) || pay(D, a, 2) { assert!(n == WIDE && w == OUT); }

            if tip(a) {
               assert!(one(n & NAR) && one(n & WIDE));
            } else if n == OUT && w == NAR {
               // shaft here
               assert_eq!(a.hot, 3);
               for i in k.row.iter() {
                  let t = c.s.y[i];
                  let at = |j: usize| pipe(D, k.p[j].g.p(D, t.q[j]));
                  if tip(at(s)) { assert!(at(r).l != NAR && at(r).r != NAR); }
               }
               // no portal
               let v = &b.vs[k.p[r].i].a;
               for &q in &v.ps {
                  let y = pipe(D, q);
                  if y.t == D && y.pal() == 15 { assert_eq!(v.gaps(p, q), 0); }
               }
            } else if n == WIDE && w == OUT {
               // other is shaft
               assert_eq!(a.hot, 0);
            } else {
               // wide
               assert!(one(w & NAR) && one(w & WIDE) && one(n & OUT) && one(n & WIDE));

               let v = &b.vs[k.p[r].i].a;
               for &q in &v.ps {
                  let y = pipe(D, q);
                  if !tip(y) || v.gaps(p, q) == 0 { continue; }
                  for &l in &v.ps {
                     let z = pipe(D, l);
                     if tip(z)
                        && v.gaps(p, l) != 0
                        && v.get(q, 1, l)
                        && y.pal() | z.pal() | 15 == 63
                        && one(y.near) == one(z.near)
                     {
                        assert_ne!(one(a.near), one(y.near));
                        assert!(!v.get(p, 1, q) && !v.get(p, 11, q));
                     }
                  }
               }
            }
         }
      }
   }

   for a in collect(b, &Quire::new(b)) {
      if a.b.d != 0 {
         if let Some((p, _)) = a.far {
            let parts = [NAR, WIDE, OUT];
            assert!(parts.iter().any(|&x| parts.iter().any(|&y| y != x && p.g.color(x) & y == 0)));
         }
      }
   }
}
