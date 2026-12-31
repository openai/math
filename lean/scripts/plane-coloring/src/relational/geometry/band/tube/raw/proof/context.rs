//! Addressing the context and checking local geometry. Recall a
//! context is a pair of square ID and zone (at some demanded site).
//!
//! The query site is known valid; matches the square; and the zone
//! satisfies the geometric feasibility test. Join valid sites with
//! feasible (pin,zone) on pin (the square's gap between axes).
//! Check at each join row that index selection of the context
//! worked, timestamps, etc.
//!
//! Then check the bar metadata once per context (not site).

use super::*;

impl Kit<'_> {
    fn pin(&self, sq: Tm) -> Tm {
        self.field("Micro.pin", &[sq])
    }

    fn feasible(&self, pin: Tm, z: Tm) -> Tm {
        self.field("Micro.zone", &[pin, z])
    }

    pub(super) fn zone(&self, s: Pattern) -> Tm {
        self.feasible(self.pin(s.sq), s.z)
    }

    fn context_ok(&self, b: &Builder, site: Tm, sq: Tm, z: Tm) -> Tm {
        let t = self.keys.open.row(site);
        let c = self.cover().contexts.rank(sq.app(z));
        let ray = b.problem().claim(RWL);
        let high = b.rank().subst(|_| site);
        let mut v = vec![
            c.below(self.cover().contexts.n()),
            self.cover().contexts.row(c).eqb(sq.app(z)),
            le(self.meta.start.row(c), t),
        ];
        for s in self.slots(c) {
            let sp = self.sp.row(s.graph);
            let index = t.app(sp);
            v.push(le(self.first.row(sp), t));
            v.push(ray.valid.subst(|_| index));
            v.push(ray.rank.subst(|_| index).ult(high));
        }
        Tm::all(&v)
    }

    fn geometry_ok(&self, c: Tm, sq: Tm, z: Tm) -> Tm {
        let diag = self.cover().diagonal.row(c);
        let corner = |i: I| diag.mux(Tm::nat(2, i ^ 1), Tm::nat(2, i));
        let mut v = vec![];
        for Slot { graph, bar, end, mid } in self.slots(c) {
            v.extend([
                self.field("Micro.guard", &[sq, bar]),
                graph.below(self.sp.n()),
                self.field("Micro.spine", &[bar]).eqb(self.sp.row(graph)),
                self.field("T.projectGap", &[bar, z]).eqb(self.gap.row(graph)),
            ]);
            let side = self.side.row(graph);
            let leg = [corner(3 * end), corner((3 * mid) ^ 1)];
            for r in 0..2 {
                let args = [bar, Tm::nat(1, r)];
                let ix = side.mux(leg[r ^ 1], leg[r]);
                v.extend([
                    self.field("Micro.corner", &args).eqb(ix),
                    self.field("Micro.frame", &args).eqb(self.frames[r].row(graph)),
                ]);
            }
        }
        Tm::all(&v)
    }

    pub(super) fn context(&self, p: &mut Proof, b: &Builder) -> [Tm; 2] {
        let s = self.pattern(b);
        // Table of valid sites
        let n = self.keys.n();
        let ix = p.bound(b.ix(), n);
        let i = Tm::index(n);
        let mask = Table::map(n, b.claim().valid.subst(|_| i.resize(JOB)));
        p.unfold(mask, ix);
        let f = crate::relational_algebra::filter(mask);
        let left = f.prove(p, ix);
        let site = |j| f.proj().row(j).resize(JOB);
        let lk = Table::map(f.n(), self.pin(self.keys.sq.row(site(Tm::index(f.n())))));
        p.unfold(lk, left);

        // Table of valid (pin,z), via concatenated index
        let w = GAP + ZONE;
        let pin = self.pin(s.sq);
        let n = 1 << w;
        let ix = p.bound(pin.app(s.z), n);
        p.project(pin, s.z);
        let pz = Tm::index(n).resize(w);
        let mask = Table::map(n, self.feasible(pz.extract(ZONE, GAP), pz.extract(0, ZONE)));
        p.unfold(mask, ix);
        let f = crate::relational_algebra::filter(mask);
        let right = f.prove(p, ix);
        let key = |j| f.proj().row(j).resize(w);
        let rk = Table::map(f.n(), key(Tm::index(f.n())).extract(ZONE, GAP));
        p.unfold(rk, right);

        // Join. Establish context_ok
        let join = crate::relational_algebra::eqjoin(lk, rk, I::MAX).unwrap();
        let row = join.prove(p, left, right);
        let n = join.n();
        let i = Tm::index(n);
        let site = site(join.left().row(i));
        let sq = self.keys.sq.row(site);
        let z = key(join.right().row(i)).extract(0, ZONE);
        p.check(n, row, self.context_ok(b, site, sq, z));
        let timing = self.context_ok(b, b.ix(), s.sq, s.z);
        assert!(p.knows(timing));

        // Verify bar-level geometry.
        let n = self.cover().contexts.n();
        let c = Tm::index(n);
        let key = self.cover().contexts.row(c);
        p.check(n, s.c, self.geometry_ok(c, key.extract(ZONE, SQ), key.extract(0, ZONE)));
        p.project(s.sq, s.z);
        let geometry = self.geometry_ok(s.c, s.sq, s.z);
        assert!(p.knows(geometry));
        [timing, geometry]
    }
}
