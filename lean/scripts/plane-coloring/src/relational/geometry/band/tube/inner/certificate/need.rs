//! AC coverage loss. Challenge a trial to provide an anchored
//! witness. Our ticket describes the target of that witness.

use super::*;

struct Kit<'a> {
    t: Tools<'a>,
    leaf: resolution::Leaf,
    child: Table,
    tag: Table,
    req: Table,
}

fn cases(d: Data, r: Tm) -> [Tm; 5] {
    moves::cases(r, |u| d.concrete(11 + u))
}

/// Guess port at corner u.
fn port(l: Labels, d: Data, u: Tm) -> Tm {
    let mut h = d.fields[11];
    for i in 1..4 {
        h = u.eqb(idx(i)).mux(d.fields[11 + i], h);
    }
    l.port(l.decode(d).b, u, h)
}

impl Kit<'_> {
    fn step(&self, i: Tm) -> Tm {
        let d = self.leaf.data(i);
        let r = self.req.row(i);
        let tag = self.tag.row(i);
        let l = self.t.labels();
        let x = l.decode(d);

        // Enough fake data to challenge on this row: anchor zone,
        // and port at the required corner in case of Mark.
        let a = port(l, d, moves::corner(r));
        let scene = Tm::pack(&[d.square(), a, a, a, a]);
        let y = x.zone().resize(SHOT);

        let mut init = moves::Initial::ac(d, tag);
        init.0[6..11].copy_from_slice(&d.fields[..5]);
        init.0[5] = moves::cell(r).mux(moves::gap(r).resize(7), Tm::ones(7));

        Tm::all(&[
            d.concrete(0),
            Tm::any(&cases(d, r)),
            self.t.field("T.validSym", &[scene, y, r]),
            self.t.need_test(scene, r).eqb(l.test(x.b, tag)),
            init.check(&self.leaf.cert, self.child.row(i), d.rank, Some(d.fuel)),
        ])
    }
}

impl Task for Kit<'_> {
    fn build(&self, s: &mut Session) {
        let a = s.root();
        let i = s.ix();
        let child = self.child.row(i);
        let play = Tm::pack(&[self.req.row(i), self.tag.row(i), self.leaf.cert.data(child).fuel]);
        let trial = s.call(a, "T.trial_need", play).atoms[0];
        s.cite(trial, resolution::CLAIM, child);
    }

    fn prove(&self, b: &Builder) -> Thm {
        let mut roots = b.query().hyps();
        let mut p = Proof::new(&roots);
        let i = b.ix();
        let n = self.leaf.n;
        roots.push(p.check_at(n, i, &[], self.step(Tm::index(n))));

        let d = self.leaf.data(i);
        let r = self.req.row(i);
        let a = self.t.labels().actual(b.key());
        a.reveal(&mut p, d, 0);
        p.each(&cases(d, r), |p, k| {
            if k != 0 {
                a.reveal(p, d, 11 + k - 1);
            }
            crate::joins::saturate(p, &roots);
            let trial = b.calls()[0].atoms[0];
            assert!(p.knows(trial.guard()));
            moves::literals(p, &self.leaf.cert, self.child.row(i), trial);
            assert!(p.contradiction());
        });
        p.prove(Tm::bool(false))
    }
}

pub(super) fn add<'a>(g: Group<'_, 'a>, p: &mut Register<'a>) {
    let mut child = vec![];
    let mut tag = vec![];
    let mut req = Column::new(moves::REQ);
    for i in 0..g.len() {
        let r = g.row(i);
        let Step::Leaf(Leaf::Need { ticket, gap, proof }) = r.node.step else { unreachable!() };
        child.push(r.batch.ids[proof as I] as I);
        tag.push(ticket as I);
        req.push(&moves::req(r.batch.book.cat.tickets[ticket as I], gap));
    }
    g.add(
        p,
        Kit {
            t: g.f.tools,
            leaf: g.leaf(),
            child: list(bits(g.f.cert.n), &child),
            tag: list(TAG, &tag),
            req: Table::intern(req),
        },
    );
}
