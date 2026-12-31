//! Turn requests for Has/Vote bans into the first challenge.
//! (Even a Vote request can use a Has refutation.)

use super::*;

struct Kit<'a> {
    t: Tools<'a>,
    cert: Cert,
    bans: Table,
    sites: Table,
    child: Table,
    tag: Table,
    vote: Table, // use vote challenge?
    req: Table,  // for Has case
}

fn port_at(k: Tm, u: I) -> Tm {
    k.extract(SQ + u * PORT, PORT)
}
fn scene(part: Tm) -> Tm {
    part.extract(4, SCENE)
}
fn selected(mask: Tm, u: I) -> Tm {
    mask.extract(u, 1)
}

fn ports(d: Data) -> [Tm; 4] {
    from_fn(|u| d.fields[11 + u])
}
fn cases(r: Tm, mask: Tm) -> [Tm; 5] {
    moves::cases(r, |u| selected(mask, u))
}

impl Kit<'_> {
    fn check(&self, i: Tm) -> Tm {
        // Read answer
        let id = self.child.row(i);
        let use_vote = self.vote.row(i);
        let r = self.req.row(i);
        let tag = self.tag.row(i);

        // Banned part
        let part = self.bans.row(i);
        let mask = part.resize(4);
        let scene = scene(part);
        let sq = scene.resize(SQ);
        let off = 4 + SCENE;
        let voted = part.extract(off, 1);
        let bar = part.extract(off + 1, BAR);
        let ray = part.extract(off + 1 + BAR, RAY);

        // Use child port fields themselves as hints
        let d = self.cert.data(id);
        let hints = ports(d);
        let init = moves::Initial::new(sq, hints, tag);
        let stamp = rank(self.t.keys(), self.sites.row(i));

        let l = self.t.labels();
        let b = l.book.row(sq);
        let hint_checks = from_fn::<_, 4, _>(|u| {
            let ok = port_at(scene, u).eqb(l.port(b, idx(u), hints[u]));
            d.wild(11 + u).or(selected(mask, u).and(ok))
        });
        let ticket = l.test(b, tag);

        Tm::all(&[
            init.check(&self.cert, id, stamp, None),
            Tm::all(&hint_checks),
            imp(
                use_vote.not(),
                Tm::all(&[
                    Tm::any(&cases(r, mask)),
                    self.t.field("T.validHas", &[scene, r]),
                    self.t.need_test(scene, r).eqb(ticket),
                ]),
            ),
            imp(use_vote, voted.and(self.t.field("T.windowTest", &[bar, ray]).eqb(ticket))),
        ])
    }
}

impl Task for Kit<'_> {
    fn build(&self, s: &mut Session) {
        let (a, i) = (s.root(), s.ix());
        let atoms = s.project(a, "T.part_full");
        let id = self.child.row(i);
        let d = self.cert.data(id);
        let play = Tm::pack(&[Tm::pack(&ports(d)), self.tag.row(i), d.fuel]);
        let x = s.call(atoms[0], "T.trial_has", play.app(self.req.row(i))).atoms[0];
        let y = s.call(atoms[1], "T.trial_vote", play).atoms[0];
        s.cite(x, resolution::CLAIM, id);
        s.cite(y, resolution::CLAIM, id);
    }

    fn prove(&self, b: &Builder) -> Thm {
        let i = b.ix();
        let mut roots = b.query().hyps();
        let mut p = Proof::new(&roots);
        let n = self.bans.n();
        roots.push(p.check_at(n, i, &[], self.check(Tm::index(n))));

        // Recovery of each selected port
        let full = b.calls()[0].witness;
        let part = self.bans.row(i);
        let mask = part.resize(4);
        let copies = from_fn::<_, 4, _>(|u| {
            imp(selected(mask, u), port_at(full, u).eqb(port_at(scene(part), u)))
        });
        roots.extend(copies);
        for copy in copies {
            p.goal(copy, |p| crate::joins::saturate(p, &roots));
        }

        let id = self.child.row(i);
        p.both(self.vote.row(i), |p, vote| {
            let trial = b.calls()[if vote { 2 } else { 1 }].atoms[0];
            let finish = |p: &mut Proof| {
                crate::joins::saturate(p, &roots);
                assert!(p.knows(trial.guard()));
                moves::literals(p, &self.cert, id, trial);
                assert!(p.contradiction());
            };
            if vote {
                finish(p);
            } else {
                p.each(&cases(self.req.row(i), mask), |p, _| finish(p));
            }
        });

        p.prove(Tm::bool(false))
    }
}

pub(super) fn add<'a>(f: Factory<'_, 'a>, claim: Claim, p: &mut Register<'a>) {
    let n = f.input.rows.len();
    let mut child = vec![I::MAX; n];
    let mut tag = vec![0; n];
    let mut vote = vec![0; n];
    let mut req = vec![0; n];

    for b in &f.draft.batches {
        for a in &b.book.answers {
            child[a.row] = b.ids[a.proof as I] as I;
            tag[a.row] = a.ticket as I;
            match b.book.cat.tickets[a.ticket as I] {
                Ticket::Window { .. } => vote[a.row] = 1,
                t => req[a.row] = moves::req(t, 0).to_usize(),
            }
        }
    }

    task(
        p,
        BAN,
        claim,
        Kit {
            t: f.tools,
            cert: f.cert.clone(),
            bans: f.input.table,
            sites: f.input.ids,
            child: list(bits(f.cert.n), &child),
            tag: list(TAG, &tag),
            vote: list(1, &vote),
            req: list(moves::REQ, &req),
        },
    );
}
