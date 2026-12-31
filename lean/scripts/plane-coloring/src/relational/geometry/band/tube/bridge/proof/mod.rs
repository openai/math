//! Proof compilation.
//!
//! * Negative register: earlier edge sym/pin pair losses. Proven via
//!   local rules and/or citations (automatic planner).
//! * Geometry checks (per group): Use bar endpoint indices to select
//!   the corresponding fields of the partial assignment. Check that
//!   the computed link is a particular test (port group), and the
//!   required projected ray and gaps check out (shot group).
//! * Bridge proof (scalar, scripted): join the geometry checks with
//!   the T.pinned challenge rule. Check the join keys and rank at the
//!   negative register citation. This avoids computing much, e.g. the
//!   full link, per bridge row.
//!
//! These are just proof requests; all unary checks etc. are to be
//! justified in Lean.

use super::*;
use crate::band_claims::Builder;
use crate::relational_algebra::{Proof, Thm};

const GAP: I = 4;
const PIN: I = RAY + GAP; // anchor x and delta, in that order
const LINK: I = 7 + 2 * PORT + 32;

fn implies(x: Tm, y: Tm) -> Tm {
    x.not().or(y)
}

const LOSS: &str = "T.BridgeLoss";

/// Negative register columns
#[derive(Clone, Copy)]
struct Loss {
    token: Table, // test index corresponding to link
    y: Table,     // projected ray
    pinned: Table,
    pin: Table,
    rank: Table, // min over uses, open+2
}

#[derive(Clone, Copy)]
struct Geo<'a> {
    public: Bridge,
    db: &'a Instance,

    // Per port group
    p_bar: Table,
    active: [Table; 2],
    gate: Table,

    // Per shot group
    s_bar: Table,
    y: Table,
}

#[derive(Clone, Copy)]
struct Entries<'a> {
    geo: Geo<'a>,
    token: Table, // test index per port group
    link: Table,  // per test
    pin: Table,   // per shot group
}

#[derive(Clone, Copy)]
struct BandComponent<'a> {
    groups: Entries<'a>,
    loss: Loss,
    prior: Table, // loss index per Bridge row
}

mod geometry;
mod losses;

impl BandComponent<'_> {
    fn challenge(self, b: &mut Builder) {
        let g = self.groups.geo;
        let pg = g.public.pg.row(b.ix());
        let sg = g.public.sg.row(b.ix());
        let play = Tm::pack(&[
            g.p_bar.row(pg),
            g.y.row(sg),
            g.active[0].row(pg),
            g.active[1].row(pg),
            g.gate.row(pg),
        ]);
        let atom = b.call(b.root(), "T.pinned", play).atoms[0];
        b.cite(atom, LOSS, self.prior.row(b.ix()));
    }

    /// Single unary check on bridge rows.
    fn join(self, row: Tm) -> Tm {
        let g = self.groups.geo;
        let l = self.loss;
        let p = g.public.pg.row(row);
        let s = g.public.sg.row(row);
        let k = self.prior.row(row);
        Tm::all(&[
            p.below(g.p_bar.n()),
            s.below(g.s_bar.n()),
            g.p_bar.row(p).eqb(g.s_bar.row(s)),
            k.below(l.rank.n()),
            l.rank.row(k).ult(g.public.rank.row(row)),
            self.groups.token.row(p).eqb(l.token.row(k)),
            g.y.row(s).eqb(l.y.row(k)),
            implies(l.pinned.row(k), self.groups.pin.row(s).eqb(l.pin.row(k))),
        ])
    }

    fn prove(self, b: &Builder) -> Thm {
        let pub_b = self.groups.geo.public;
        let pg = pub_b.pg.row(b.ix());
        let sg = pub_b.sg.row(b.ix());
        let mut seams = b.query().hyps();
        let mut p = Proof::new(&seams);
        let n = pub_b.rank.n();
        p.check_at(n, b.ix(), &[], self.join(Tm::index(n)));
        self.groups.endpoints(&mut p, b.key(), pg, sg, &mut seams);

        // All group checks apply. Split by ports used so that the
        // selected fields alone determine the link. The remaining
        // reasoning is bit seam saturation and boolean logic.
        let [left, right] = self.groups.geo.active.map(|m| m.row(pg));
        let pinned = self.loss.pinned.row(self.prior.row(b.ix()));
        crate::joins::saturate(&mut p, &seams);
        p.cases::<()>(left, |p, _| {
            p.cases(right, |p, _| {
                crate::joins::saturate(p, &seams);
                assert!(p.knows(b.calls()[0].atoms[0].guard()));
                p.cases(pinned, |p, _| {
                    assert!(p.contradiction());
                    Ok(())
                })
            })
        })
        .unwrap();
        p.prove(Tm::bool(false))
    }
}

pub(super) fn install<'a>(
    db: &'a Instance,
    p: &mut Register<'a>,
    public: Bridge,
    plan: &Plan,
    claim: Claim,
) {
    if plan.rows.is_empty() {
        p.add(BRIDGE, claim, |_| {});
        p.certify_with(BRIDGE, |b| Proof::new(&b.query().hyps()).prove(Tm::bool(false)));
        return;
    }
    let groups = Geo::new(public, db, plan).prepare();
    let r = losses::install(groups, p, plan);
    p.add(BRIDGE, claim, move |s| r.challenge(s));
    p.certify_with(BRIDGE, move |b| r.prove(b));
}
