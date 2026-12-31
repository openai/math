//! From occurrence of a ray on the spine of a slot to an arc edge.
//!
//! Rather than enumerate slot × ray (or worse × site), we need only
//! check the distinct graph × active-ray pairs: a graph fixes the
//! effective bar geometry and orientation.

use super::*;

impl Kit<'_> {
    fn ray_sp(&self, y: Tm) -> Tm {
        self.field("Micro.sp", &[y])
    }

    fn ray_gap(&self, y: Tm) -> Tm {
        self.field("Micro.gap", &[y])
    }

    pub(super) fn transfer(&self, g: Tm, y: Tm) -> [Tm; 2] {
        // Pull back both pipes of a ray through the frames.
        let [a, b] =
            from_fn(|r| self.field("Micro.turn", &[self.frames[r].row(g), y, Tm::nat(1, r)]));
        let s = self.side.row(g);
        [s.mux(b, a), s.mux(a, b)]
    }

    pub(super) fn graph_cond(&self, death: Table, g: Tm, y: Tm, t: Tm) -> Tm {
        Tm::all(&[
            g.below(self.sp.n()),
            y.below(death.n()),
            self.ray_sp(y).eqb(self.sp.row(g)),
            self.ray_gap(y).eqb(self.gap.row(g)),
            le(self.first.row(self.sp.row(g)), t),
            t.ult(death.row(y)),
        ])
    }

    pub(super) fn graph_lemma(&self, death: Table) -> Thm {
        assert_eq!(death.bits(), RAY);
        let arcs = self.meta.arcs;
        let e = self.cover().entry;
        let [g, y, t] = vars([self.sp.bits(), RAY, RANK_W]);
        let mut p = Proof::new(&[self.graph_cond(death, g, y, t)]);

        // y survived at least the first demanded stamp on its lane.
        let ix = Tm::index(death.n());
        let start = |y| self.first.row(self.ray_sp(y));
        let active = Table::map(death.n(), start(ix).ult(death.row(ix)));
        p.le_lt_trans(start(y), t, death.row(y));
        p.unfold(active, y);
        let f = crate::relational_algebra::filter(active);
        let i = f.prove(&mut p, y);

        // Join with graph on spine and gap.
        let ix = f.proj().row(Tm::index(f.n()));
        let rk = Table::map(f.n(), self.ray_sp(ix).app(self.ray_gap(ix)));
        let ix = Tm::index(self.sp.n());
        let gk = Table::map(self.sp.n(), self.sp.row(ix).app(self.gap.row(ix)));
        p.unfold(rk, i);
        p.unfold(gk, g);
        let join = crate::relational_algebra::eqjoin(gk, rk, I::MAX).unwrap();
        let cursor = join.prove(&mut p, g, i);

        // Each joined row. Check the geometric transform,
        // and supply both entry cursors, lasting long enough.
        let n = join.n();
        let (ok, via, dl, dr) = {
            let ix = Tm::index(n);
            let g = join.left().row(ix);
            let y = f.proj().row(join.right().row(ix));
            let end = death.row(y);
            let [a, b] = self.transfer(g, y);
            let key = g.app(a);
            let via = hint(n, arcs.via.rank(key));
            let dom = arcs.dom.row(g);
            let near = arcs.near.row(via);
            let dl = hint(n, e.rank(dom, a));
            let dr = hint(n, e.rank(near, b));
            let ok = Tm::all(&[
                via.below(arcs.via.n()),
                arcs.via.row(via).eqb(key),
                e.has(dom, a, dl),
                e.has(near, b, dr),
                le(end, e.until.row(dl)),
                le(end, e.until.row(dr)),
            ]);
            (ok, via, dl, dr)
        };
        p.check(n, cursor, ok);
        p.rank_inverse(arcs.via, via.at(cursor));
        for j in [dl.at(cursor), dr.at(cursor)] {
            p.lt_le_trans(t, death.row(y), e.until.row(j));
            e.cursor(&mut p, j);
        }
        let [a, b] = self.transfer(g, y);
        p.prove(arcs.edge(e, g, a, b, t))
    }
}
