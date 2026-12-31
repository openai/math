//! Domain exclusion leaf: use gate expiry.

use super::*;

struct Kit {
    pos: Positive,
    versions: Versions,
    sites: Table,
    leaf: resolution::Leaf,
}

impl Kit {
    /// Every mask bit in a version has expiry ≤ request stamp.
    /// Checked by crossing versions with their 128 bit indices.
    fn expired(&self, p: &mut Proof, id: Tm, x: Tm) {
        let v = self.versions;
        let n = v.family.n();
        let i = Tm::index(n);
        let k = Tm::var(7, 1);
        let bound = imp(
            resolution::bit(v.neg.row(i), k),
            le(self.pos.g.expiry(v.family.row(i), k), v.open.row(i)),
        );

        let space = product(p, n, id, x);
        p.check_on(&space, bound);
    }

    fn cases(&self, d: Data, family: Tm) -> Vec<(I, Tm)> {
        let b = self.pos.l.book.row(d.square());
        let g = self.pos.g;
        let mut v = vec![(0, d.pivot_is(0).and(family.eqb(g.zp.row(b))))];

        let z = d.fields[0];
        // Dynamic corner for verified lookups.
        let a = d.pivot.resize(2).sub(idx(1));
        let one = g.one(b, z, a);
        let neighbors: [Tm; 2] = from_fn(|j| {
            let q = |u: I| d.fields[1 + (u ^ (j + 1))];
            (1..4).fold(q(0), |r, u| d.pivot_is(u + 1).mux(q(u), r))
        });
        for u in 0..4 {
            let i = u + 1;
            let base = d.pivot_is(i).and(d.concrete(0));
            v.push((i, base.and(family.eqb(one))));
            for j in 0..2 {
                let two = g.two(b, z, a, Tm::nat(1, j), neighbors[j]);
                v.push((i, base.and(d.concrete(1 + (u ^ (j + 1)))).and(family.eqb(two))));
            }
        }
        v
    }
}

impl Task for Kit {
    fn build(&self, s: &mut Session) {
        let site = self.sites.row(s.ix());
        self.pos.cite(s, site);
    }

    fn prove(&self, b: &Builder) -> Thm {
        let v = self.versions;
        let family = |i: Tm| v.family.row(v.id.row(i));
        let hyps = b.query().hyps();
        let mut p = Proof::new(&hyps);
        crate::joins::saturate(&mut p, &hyps);

        let conditions = |cases: &[(I, Tm)]| cases.iter().map(|x| x.1).collect::<Vec<_>>();
        let ok = {
            let i = Tm::index(self.leaf.n);
            let d = self.leaf.data(i);
            let id = v.id.row(i);
            let site = self.sites.row(i);
            Tm::all(&[
                self.pos.earlier(site, d),
                id.below(v.family.n()),
                d.mask.eqb(v.neg.row(id)),
                self.pos.keys.open.row(site).eqb(v.open.row(id)),
                Tm::any(&conditions(&self.cases(d, family(i)))),
            ])
        };
        p.check(self.leaf.n, b.ix(), ok);

        let id = v.id.row(b.ix());
        let d = self.leaf.data(b.ix());
        let actual = self.leaf.cert.actual(b.key());
        let cases = self.cases(d, family(b.ix()));
        p.each(&conditions(&cases), |p, k| {
            let i = cases[k].0;
            d.learn_bit(p, &actual, i);
            self.expired(p, id, actual[i]);
            // Positive strict inequality and version upper bound contradict.
            assert!(p.contradiction());
        });

        p.prove(Tm::bool(false))
    }
}

pub(super) fn add<'a>(g: Group<'_, 'a>, p: &mut Register<'a>) {
    g.add(p, Kit { pos: g.f.tools.pos, versions: g.f.versions, sites: g.sites(), leaf: g.leaf() });
}
