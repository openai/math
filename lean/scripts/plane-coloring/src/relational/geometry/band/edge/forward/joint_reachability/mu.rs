//! Composing static (cut + outlets) and dynamic (outlet elimination)
//! claims for joint_reachability filters.
//!
//! A Sym challenge forces the seed arc and reachability back to its source.
//! Static clause B says any arc violating the cut uses an outlet. Dynamic
//! clause A says outlet pairs are impossible in this job. Therefore: a seed
//! arc starts outside and finishes inside the cut; and no arc goes from
//! inside to outside. The reachable states are inside (Cv.Reach); executing
//! the challenge produces a contradiction.
//!
//! For these claims the job validity condition includes validity and rank
//! check for its static clause; their proof queries then close purely
//! symbolically. These side-conditions are checked in one pass when
//! invoking Cv.Exclude from the loss reason (one row/job).

use crate::band_claims::{Atom, Builder, Claim, Pack, Session, sub};
use crate::relational_algebra::Tm;

const A: &str = "Cv.A";
const B: &str = "Cv.B";
const REACH: &str = "Cv.Reach";
const EXCLUDE: &str = "Cv.Exclude";

fn arc(s: &mut Session, arc: Atom, cls: Tm) {
    s.cite(arc, B, cls);
    let pairs = s.project(arc, "Cv.pairs");
    s.cite(pairs[0], A, s.ix());
    s.cite(pairs[1], A, s.ix());
}

fn symbolic(b: &Builder) -> crate::relational_algebra::Thm {
    let hs = b.query().hyps();
    let mut p = crate::relational_algebra::Proof::new(&hs);
    p.ult_self(b.rank());
    crate::joins::saturate(&mut p, &hs);
    assert!(p.contradiction());
    p.prove(Tm::bool(false))
}

/// `cls` maps job index (var 1) to clause index;
/// `phi` maps clause and JKey to cut bit.
pub fn register(p: &mut Pack, cls: Tm, phi: impl Fn(Tm, Tm) -> Tm) {
    let a = p.problem().claim(A);
    let b = p.problem().claim(B);
    let job = a.ix();

    let key = p.schema().key("E.Sym");
    let w = key.w();
    // Both guards depend only on the Sym prefix. Re-use at a dummy suffix.
    let aw = key.resize(p.schema().w(&a.pred));
    let bw = key.resize(p.schema().w(&b.pred));
    let aguard = sub(&[aw, job])(a.guard);
    let args = [bw, cls];
    let mut bf = sub(&args);
    let excl = Claim {
        pred: "E.Sym".into(),
        ix_w: a.ix_w,
        rank: a.rank,
        priority: a.priority.max(b.priority) + 2,
        valid: Tm::all(&[a.valid, bf(b.valid), a.rank.ult(bf(b.rank)).not()]),
        guard: aguard.and(bf(b.guard)),
        effect: Tm::bool(false),
    };
    let reach = p.schema().key("E.JReach");
    let fwd = reach.extract(w, 1);
    let state = reach.extract(w + 1, reach.w() - w - 1);
    p.add(
        REACH,
        Claim {
            pred: "E.JReach".into(),
            priority: excl.priority - 1,
            guard: sub(&[reach.resize(w), job])(excl.guard).and(fwd),
            effect: phi(cls, state),
            ..excl
        },
        move |s| {
            let out = s.project(s.root(), "Cv.expand");
            arc(s, out[0], cls);
            s.cite(out[1], REACH, s.ix());
        },
    );
    p.add(EXCLUDE, excl, move |s| {
        let out = s.project(s.root(), "Cv.start");
        arc(s, out[0], cls);
        s.cite(out[1], REACH, s.ix());
    });
    p.certify_with(REACH, symbolic);
    p.certify_with(EXCLUDE, symbolic);
}

/// Compact Sym-loss reason with job index.
pub fn finish(s: &mut Session, job: Tm) {
    s.cite(s.root(), EXCLUDE, job);
    s.scan(s.ix());
}
