//! Gap leaf. Trial yields compatible zones. For each row, check
//! incompatibility for each gap in the mask (4-bit domain).

use super::*;

impl Tools<'_> {
    pub fn compat(self, z: Tm, gap: Tm, y: Tm) -> Tm {
        // Independent of scene.
        self.field("T.compat", &[Tm::zero(SCENE), z, gap, y])
    }
}

struct Kit<'a>(Tools<'a>, resolution::Leaf);

impl Kit<'_> {
    fn excluded(&self, d: Data, gap: Tm) -> Tm {
        let x = self.0.labels().decode(d);
        imp(resolution::bit(d.mask, gap.resize(7)), self.0.compat(x.xzone(), gap, x.zone()).not())
    }
}

impl Task for Kit<'_> {
    fn build(&self, s: &mut Session) {
        let a = s.root();
        let pair = s.project(a, "T.trial_pair")[0];
        s.project(pair, "T.pair_facts");
    }

    fn prove(&self, b: &Builder) -> Thm {
        let Kit(t, l) = self;
        let mut roots = b.query().hyps();
        let mut p = Proof::new(&roots);

        let row = l.data(Tm::index(l.n));
        p.check(l.n, b.ix(), Tm::all(&[row.concrete(0), row.concrete(6), row.pivot_is(5)]));

        let a = t.labels().actual(b.key());
        let d = l.data(b.ix());
        a.reveal(&mut p, d, 0);
        a.reveal(&mut p, d, 6);
        d.learn_bit(&mut p, &a.fields(), 5);

        let gap = b.key().resize(PAYLOAD).extract(SCENE + SHOT, 4);
        let space = product(&mut p, l.n, b.ix(), gap);
        p.check_on(&space, self.excluded(row, Tm::var(4, 1)));
        roots.push(self.excluded(d, gap));

        crate::joins::saturate(&mut p, &roots);
        p.prove(Tm::bool(false))
    }
}

pub(super) fn add<'a>(g: Group<'_, 'a>, p: &mut Register<'a>) {
    g.add(p, Kit(g.f.tools, g.leaf()));
}
