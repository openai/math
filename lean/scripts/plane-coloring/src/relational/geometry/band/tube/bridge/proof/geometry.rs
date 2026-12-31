//! Geometry computation and associated unary checks.

use super::*;

/// Distinct row interning.
fn distinct(col: &crate::relational_algebra::Column) -> (Table, Table) {
    let mut keys = crate::relational_algebra::Column::new(col.w());
    let mut ids = vec![0; col.len()];
    let mut last = None;
    for i in col.argsort() {
        if last.is_none_or(|j| !col.cmp_at(i, j).is_eq()) {
            last = Some(i);
            keys.push(&col.get(i));
        }
        ids[i] = keys.len() - 1;
    }
    (tab(&ids, crate::relational_algebra::bits(keys.len()), |i| *i), Table::intern(keys))
}

// Follow Lean's test `if i == j ...`, including the Bool→Prop layer.
fn is(i: Tm, j: I) -> Tm {
    i.eqb(Tm::nat(2, j)).eqb(Tm::bool(true))
}

fn pick(i: Tm, xs: [Tm; 4]) -> Tm {
    let mut ans = xs[3];
    for j in (0..3).rev() {
        ans = is(i, j).mux(xs[j], ans);
    }
    ans
}

impl Partial {
    fn masks(self, r: Tm, i: Tm) -> Tm {
        pick(i, self.mask.map(|t| t.row(r)))
    }

    fn values(self, r: Tm, i: Tm) -> Tm {
        pick(i, self.value.map(|t| t.row(r)))
    }

    /// If the partial assignment hits and masks this corner, the
    /// corresponding actual value agrees with the specified one.
    fn select(self, p: &mut Proof, r: Tm, i: Tm, actual: [Tm; 4]) -> Tm {
        assert!(p.knows(self.hit(r, actual)));
        let h = implies(self.masks(r, i), pick(i, actual).eqb(self.values(r, i)));
        fn cases(p: &mut Proof, i: Tm, j: I) -> Result<(), ()> {
            if j < 3 {
                p.cases(is(i, j), |p, hit| if hit { Ok(()) } else { cases(p, i, j + 1) })?;
            }
            Ok(())
        }
        p.disprove(h.not(), |p| cases(p, i, 0)).unwrap();
        h
    }
}

impl<'a> Geo<'a> {
    pub(super) fn new(public: Bridge, db: &'a Instance, p: &Plan) -> Self {
        let bar = |i: I| p.bars[i].inc.bar[0];
        Self {
            public,
            db,
            p_bar: tab(&p.pg, BAR, |g| bar(g.bar)),
            active: from_fn(|r| tab(&p.pg, 1, |g| g.p[r].is_some() as I)),
            gate: tab(&p.pg, 1, |g| (g.gate && g.p.iter().all(Option::is_some)) as I),
            s_bar: tab(&p.sg, BAR, |g| bar(g.bar)),
            y: tab(&p.sg, RAY, |g| g.y),
        }
    }

    fn field(self, f: &str, args: &[Tm]) -> Tm {
        self.db.scalars[f].at(args)
    }

    fn corners(self, bar: Tm) -> [Tm; 2] {
        from_fn(|r| self.field("Micro.corner", &[bar, Tm::bool(r != 0)]))
    }

    fn trial(self, pg: Tm) -> Tm {
        let bar = self.p_bar.row(pg);
        let [i, j] = self.corners(bar);
        let [a, b] = self.active.map(|t| t.row(pg));
        let p = self.public.p;
        self.field("Pin.test", &[bar, a, b, self.gate.row(pg), p.values(pg, i), p.values(pg, j)])
    }

    fn pin(self, sg: Tm) -> Tm {
        let bar = self.s_bar.row(sg);
        let x = self.field("Pin.x", &[bar]);
        let d = self.field("Pin.delta", &[bar, self.public.z.row(sg)]);
        Tm::pack(&[x, d])
    }

    pub(super) fn prepare(self) -> Entries<'a> {
        let n = self.p_bar.n();
        let (token, link) = distinct(&Table::map(n, self.trial(Tm::index(n))).data());
        let n = self.s_bar.n();
        let pin = Table::intern(Table::map(n, self.pin(Tm::index(n))).data());
        Entries { geo: self, token, link, pin }
    }
}

impl Entries<'_> {
    /// Trial reproduces the indicated link.
    fn test(self, pg: Tm) -> Tm {
        let g = self.geo;
        let [a, b] = g.active.map(|t| t.row(pg));
        let [i, j] = g.corners(g.p_bar.row(pg));
        Tm::all(&[
            implies(a, g.public.p.masks(pg, i)),
            implies(b, g.public.p.masks(pg, j)),
            g.trial(pg).eqb(self.link.row(self.token.row(pg))),
        ])
    }

    /// Ray and gap projections agree.
    fn anchor(self, sg: Tm) -> Tm {
        let g = self.geo;
        let b = g.public;
        let sq = b.sq.row(sg);
        let [q0, q1, q2, q3] = b.q.value.map(|t| t.row(sg));
        let shot = Tm::pack(&[b.z.row(sg), q0, q1, q2, q3]);
        let bar = g.s_bar.row(sg);
        let [i, j] = g.corners(bar);
        Tm::all(&[
            b.q.masks(sg, i),
            b.q.masks(sg, j),
            g.field("Micro.guard", &[sq, bar]),
            g.field("Pin.matchesRay", &[bar, g.y.row(sg), shot]),
            g.pin(sg).eqb(self.pin.row(sg)),
        ])
    }

    pub(super) fn endpoints(self, p: &mut Proof, key: Tm, pg: Tm, sg: Tm, seams: &mut Vec<Tm>) {
        let g = self.geo;
        let b = g.public;

        // Require these corner groups to check out as above.
        let n = g.p_bar.n();
        seams.push(p.check_at(n, pg, &[], self.test(Tm::index(n))));
        let n = g.s_bar.n();
        seams.push(p.check_at(n, sg, &[], self.anchor(Tm::index(n))));

        // Connect the specified fields to the scene and shot.
        let ports = from_fn(|j| key.extract(SQ + j * PORT, PORT));
        let pipes = from_fn(|j| key.extract(SCENE + ZONE + j * PIPE, PIPE));
        for corner in g.corners(g.p_bar.row(pg)) {
            seams.push(b.p.select(p, pg, corner, ports));
            seams.push(b.q.select(p, sg, corner, pipes));
        }
    }
}
