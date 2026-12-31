//! AC exit loss. Challenge from the exact anchor toward a zone
//! boundary. Each possible kind of exit has a child ticket.

use super::*;

struct Kit<'a> {
    t: Tools<'a>,
    leaf: resolution::Leaf,
    base: Table,
    side: Table,
    child: Table,
}

fn case(j: I) -> Tm {
    Tm::nat(3, j)
}

/// Last three bits of exit witness, giving the case.
fn selector(call: &crate::band_claims::Call) -> Tm {
    call.witness.extract(SHOT + 4, 3)
}

impl Kit<'_> {
    fn child(&self, i: Tm, j: Tm) -> Tm {
        self.child.row(i.app(j))
    }

    fn check(&self, i: Tm, j: Tm) -> Tm {
        let d = self.leaf.data(i);
        let tag = self.base.row(i).add(j.resize(TAG));
        let init = moves::Initial::ac(d, tag);

        let l = self.t.labels();
        let x = l.decode(d);
        let y = Tm::pack(&[x.zone(), x.pipe(0), x.pipe(1), x.pipe(2), x.pipe(3)]);
        let ticket = self.t.field(
            "T.exitTest",
            &[
                Tm::zero(SCENE), // ignored
                y,
                self.side.row(i),
                j,
            ],
        );

        imp(
            j.below(5),
            Tm::all(&[
                Tm::all(&from_fn::<_, 5, _>(|a| d.concrete(a))),
                ticket.eqb(l.test(x.b, tag)),
                init.check(&self.leaf.cert, self.child(i, j), d.rank, Some(d.fuel)),
            ]),
        )
    }
}

impl Task for Kit<'_> {
    fn build(&self, s: &mut Session) {
        let a = s.root();
        let i = s.ix();
        let fuel =
            Tm::pack(&from_fn::<_, 5, _>(|j| self.leaf.cert.data(self.child(i, case(j))).fuel));
        let play = Tm::pack(&[self.side.row(i), self.base.row(i), fuel]);
        let call = s.call(a, "T.trial_exit", play);
        s.cite(call.atoms[0], resolution::CLAIM, self.child(i, selector(&call)));
    }

    fn prove(&self, b: &Builder) -> Thm {
        let call = &b.calls()[0];
        let trial = call.atoms[0];
        let i = b.ix();
        let j = selector(call);
        let c = &self.leaf.cert;
        let id = self.child(i, j);
        let fuel = resolution::fuel(trial.key()).eqb(c.data(id).fuel);

        let mut roots = b.query().hyps();
        let mut p = Proof::new(&roots);

        let n = self.leaf.n;
        let space = product(&mut p, n, i, j);
        p.check_on(&space, self.check(Tm::index(n), Tm::var(3, 1)));
        roots.extend([self.check(i, j), fuel]);
        crate::joins::saturate(&mut p, &roots);
        assert!(p.knows(j.below(5)));
        assert!(p.knows(self.check(i, j)));

        let d = self.leaf.data(i);
        let a = self.t.labels().actual(b.key());
        for k in 0..5 {
            a.reveal(&mut p, d, k);
        }
        crate::joins::saturate(&mut p, &roots);

        // By cases on j, the selected fuel agrees. Everything
        // else transfers without the case split.
        let cases = |x: Tm| from_fn::<_, 5, _>(|k| x.eqb(case(k)));
        p.check(5, j, Tm::any(&cases(Tm::index(5))));
        p.goal(fuel, |p| p.each(&cases(j), |_, _| {}));

        moves::literals(&mut p, c, id, trial);
        p.prove(Tm::bool(false))
    }
}

pub(super) fn add<'a>(g: Group<'_, 'a>, p: &mut Register<'a>) {
    let mut base = vec![];
    let mut side = vec![];
    let mut child = vec![];
    for i in 0..g.len() {
        let r = g.row(i);
        let Step::Leaf(Leaf::Exit(e)) = &r.node.step else { unreachable!() };
        base.push(e.first as I);
        match r.batch.book.cat.tickets[e.first as I] {
            Ticket::Exit { side: s, .. } => side.push(s as I),
            _ => unreachable!(),
        }
        child.extend(e.proof.map(|id| r.batch.ids[id as I] as I));
        child.extend([0; 3]);
    }

    g.add(
        p,
        Kit {
            t: g.f.tools,
            leaf: g.leaf(),
            base: list(TAG, &base),
            side: list(1, &side),
            child: list(bits(g.f.cert.n), &child),
        },
    );
}
