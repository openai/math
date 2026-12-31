//! Resolution leaves coming from lane conflicts and node dyad conflicts.
//!
//! For either, project a Trial to a pair (x,y). Then:
//!
//! * Bar: apply Bridge ban on y (zone/endpoint pipes, optional ports).
//! * Dyad: apply N.MemoPair node ban at one corner on the pair itself.
//!
//! The bans refer to actual values whereas leaf claims refer to short
//! codes. Check that on each row, leaf *concrete* literals suffice for
//! the projection coordinates we need and decode to banned data. Other
//! coordinates of the Trial don't need to be matched.

use super::*;

struct Bar {
    leaf: resolution::Leaf,
    labels: Labels,
    bridge: bridge::Bridge,
}

struct Dyad {
    leaf: resolution::Leaf,
    labels: Labels,
    corner: Table,
}

pub(super) fn add<'a>(g: Group<'_, 'a>, p: &mut Register<'a>) {
    let leaf = g.leaf();
    let labels = g.f.tools.labels();
    match g.name {
        BAR_NEG => {
            let rows = (0..g.len()).map(|i| input(g, i)).collect();
            let bridge = bridge::register(g.f.tools.reg, p, rows);
            g.add(p, Bar { leaf, labels, bridge });
        }
        PAIR_NEG => {
            let corner = tab(g.len(), 2, |i| {
                let ps = g.row(i).node.clause.cube.p;
                ps.iter().position(|&x| x != conflict::ANY_P).unwrap()
            });
            g.add(p, Dyad { leaf, labels, corner });
        }
        _ => unreachable!(),
    }
}

fn input(g: Group, i: I) -> bridge::Row {
    let row = g.row(i);
    let cat = &row.batch.book.cat;
    let Step::Leaf(Leaf::Bridge { bar, y, ends, gate }) = row.node.step else { unreachable!() };
    let cube = row.node.clause.cube;
    let us = ends.map(|u| u as I);
    let z = cube.a[0] as I;
    bridge::Row {
        bar: bar as I,
        y: y as I,
        gate,
        open: g.site(i).phase.snap.open,
        p: us.map(|u| {
            let x = cube.p[u];
            (x != conflict::ANY_P).then(|| cat.ports[u][x as I])
        }),
        z: cat.zones[z],
        q: us.map(|u| cat.pipes[z][u][cube.a[1 + u] as I]),
    }
}

impl Bar {
    /// Unary check on the leaf row.
    fn ok(&self, x: Tm) -> Tm {
        let b = self.bridge;
        let pg = b.pg.row(x);
        let sg = b.sg.row(x);
        let d = self.leaf.data(x);
        let v = self.labels.decode(d);
        let mut ok = vec![
            b.rank.row(x).ult(d.rank),
            d.square().eqb(b.sq.row(sg)),
            d.concrete(0),
            v.zone().eqb(b.z.row(sg)),
        ];
        for u in 0..4 {
            for (field, part, g, decoded) in
                [(1 + u, b.q, sg, v.pipe(u)), (11 + u, b.p, pg, v.port(u))]
            {
                let hit = decoded.eqb(part.value[u].row(g));
                ok.push(imp(part.mask[u].row(g), d.concrete(field).and(hit)));
            }
        }
        Tm::all(&ok)
    }
}

impl Task for Bar {
    fn build(&self, s: &mut Session) {
        let a = s.project(s.root(), "T.trial_pair")[0];
        let y = s.project(a, "T.pair_facts")[1];
        s.cite(y, bridge::BRIDGE, s.ix());
    }

    fn prove(&self, out: &Builder) -> Thm {
        let y = out.calls()[1].atoms[1].key();
        let mut cuts = out.query().hyps();
        let mut p = Proof::new(&cuts);
        let x = out.ix();
        let d = self.leaf.data(x);
        let a = self.labels.actual(out.key());
        let b = self.bridge;
        let n = self.leaf.n;

        let ok = p.check_at(n, x, &[], self.ok(Tm::index(n)));
        cuts.push(ok);
        crate::joins::saturate(&mut p, &cuts);
        a.reveal(&mut p, d, 0);

        // Prove the conjuncts of the Bridge guard, some conditional.
        for u in 0..4 {
            let port = y.extract(SQ + u * PORT, PORT);
            let pipe = y.extract(SCENE + ZONE + u * PIPE, PIPE);
            for (field, part, g, val) in
                [(1 + u, b.q, b.sg.row(x), pipe), (11 + u, b.p, b.pg.row(x), port)]
            {
                let hit = val.eqb(part.value[u].row(g));
                p.goal(imp(part.mask[u].row(g), hit), |p| a.reveal(p, d, field));
            }
        }
        p.prove(Tm::bool(false))
    }
}

impl Dyad {
    fn here(&self, i: Tm) -> [Tm; 4] {
        from_fn(|u| self.corner.row(i).eqb(idx(u)))
    }

    fn shape(&self, i: Tm) -> Tm {
        let here = self.here(i);
        let d = self.leaf.data(i);
        let mut ok = vec![Tm::any(&here), d.concrete(0), d.concrete(5), d.concrete(6)];
        for u in 0..4 {
            let yes = Tm::all(&[d.concrete(1 + u), d.concrete(7 + u), d.concrete(11 + u)]);
            ok.push(imp(here[u], yes));
        }
        Tm::all(&ok)
    }

    /// Dummy Trial record for filling in the citation. Only the gap
    /// and selected port and pipes should matter; the zones are used
    /// in decoding pipe literals.
    fn virtual_key(&self, i: Tm) -> Tm {
        let d = self.leaf.data(i);
        let v = self.labels.decode(d);
        let mut fields = vec![d.square()];
        fields.extend((0..4).map(|u| v.port(u)));
        fields.push(v.xzone());
        fields.extend((0..4).map(|u| v.xpipe(u)));
        fields.push(d.fields[5].resize(4));
        fields.push(v.zone());
        fields.extend((0..4).map(|u| v.pipe(u)));
        fields.push(Tm::zero(TICKET + 4 * HINT + TAG + 32));
        Tm::pack(&fields)
    }

    fn fill(&self, t: Tm) -> Tm {
        let i = Tm::index(self.leaf.n);
        crate::band_claims::sub(&[self.virtual_key(i), i])(t)
    }
}

impl Task for Dyad {
    fn build(&self, s: &mut Session) {
        let a = s.project(s.root(), "T.trial_pair")[0];
        let n = s.call(a, "T.node", self.corner.row(s.ix())).atoms[0];

        // Get default memo citation. Also use it on decoded data
        // to precompute the addresses we actually want, and cite
        // explicitly at those (so as not to need the lookup).
        let k = s.query().rules.len();
        s.memo(n, "N.MemoPair");
        let ix = self.fill(s.query().rules[k].key);
        let hints = Table::lit(Table::map(self.leaf.n, ix).data());
        s.cite(n, "N.MemoPair", hints.row(s.ix()));
    }

    fn prove(&self, out: &Builder) -> Thm {
        let mut cuts = out.query().hyps();
        let mut p = Proof::new(&cuts);
        let x = out.ix();
        let d = self.leaf.data(x);
        let a = self.labels.actual(out.key());
        let n = self.leaf.n;

        // Unary check: the memo citation fits when projected from
        // the virtual record.
        let ok = self.shape(Tm::index(n)).and(self.fill(out.query().rules.last().unwrap().guard));
        cuts.push(p.check_at(n, x, &[], ok));

        // Under each corner, decoded values match the actual ones
        // where needed by the projection. Thus the ban applies.
        p.each(&self.here(x), |p, u| {
            for i in [0, 6, 1 + u, 7 + u, 11 + u] {
                a.reveal(p, d, i);
            }
            crate::joins::saturate(p, &cuts);
        });
        p.prove(Tm::bool(false))
    }
}
