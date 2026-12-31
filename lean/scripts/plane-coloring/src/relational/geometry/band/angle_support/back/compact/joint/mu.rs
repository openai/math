//! Prove cuts of joint-arc graphs using the symbolic rule system.
//!
//! A cut token (row) gives two red regions (forwards/backwards), each
//! claimed unreachable, and names left/right pair-ban targets. If every
//! actual arc arising in either challenge touches one of those regions,
//! the challenge fails and we can ban that pair.
//!
//! The Arc claim checks the concrete cuts against losses. The claims
//! proved here derive the bans by μ descent; its queries don't even
//! need to open the tables representing the cut. A final claim (outside
//! this module) links the actual task to the cut token.

use crate::band_claims::{Builder, Claim, Pack, Session};
use crate::relational_algebra::{Proof, Thm, Tm, bits};
use crate::relational_rules::Instance;
use std::rc::Rc;

use super::{ARC, Code};

const REACH: &str = "ang/E/JointCut/Reach";

fn duo(right: bool) -> &'static str {
    if right { "ang/E/JointCut/R" } else { "ang/E/JointCut/L" }
}

/// The constraint on an arc, given targeting and cut-membership bits.
///
/// * If after-key red (fw), can't be seed, and before-key red (fw).
/// * Likewise backwards.
/// * Targeted arc => red-fw before or red-back after.
pub(super) fn condition(tl: Tm, tr: Tm, seam: Tm, fl: Tm, fr: Tm, bl: Tm, br: Tm) -> Tm {
    let bad_f = fr.and(seam.or(fl.not()));
    let bad_b = bl.and(seam.or(br.not()));
    let miss = tl.or(tr).and(fl.not()).and(br.not());
    bad_f.or(bad_b).or(miss).not()
}

fn symbolic(b: &Builder, split: Option<Tm>) -> Thm {
    let hs = b.query().hyps();
    let mut p = Proof::new(&hs);
    p.ult_self(b.rank());
    if let Some(s) = split {
        let mut q = p.clone();
        q.assume(s);
        crate::joins::saturate(&mut q, &hs);
        p.refute(&q);
    }
    crate::joins::saturate(&mut p, &hs);
    p.prove(Tm::bool(false))
}

/// Registers the symbolic claims; returns the arc condition claim.
pub(super) fn claims(p: &mut Pack, inst: &Instance, code: Rc<Code>) -> Claim {
    let w = p.schema().w("E.Sym");
    let reach = p.schema().key("E.JReach");
    let pair = p.schema().key("E.Pair");
    let arc = p.schema().key("Cv.Arc");
    let i = Tm::var(bits(code.n), 1);
    let rank = code.rank(i);
    let sym = code.sym(i);

    let claim = |pred: &str, key: Tm, priority, effect| Claim {
        pred: pred.to_string(),
        ix_w: i.w(),
        rank,
        priority,
        valid: i.below(code.n),
        guard: key.resize(w).eqb(sym),
        effect,
    };

    let fwd = reach.extract(w, 1);
    let state = reach.extract(w + 1, reach.w() - w - 1);
    let effect = code.red(i, fwd, state).not();
    p.add(REACH, claim("E.JReach", reach, 1001, effect), |s| {
        let out = s.project(s.root(), "Cv.expand");
        s.cite(out[0], ARC, s.ix());
        s.cite(out[1], REACH, s.ix());
    });
    p.certify_with(REACH, move |b| symbolic(b, Some(fwd)));

    for right in [false, true] {
        let effect = code.target(i, right, pair.extract(w, 4), pair.extract(w + 4, 18)).not();
        p.add(duo(right), claim("E.Pair", pair, 1002, effect), move |s| {
            let out = s.project(s.root(), if right { "E.pair_jr" } else { "E.pair_jl" });
            s.cite(out[0], ARC, s.ix());
            s.cite(out[1], REACH, s.ix());
            s.cite(out[2], REACH, s.ix());
        });
        p.certify_with(duo(right), |b| symbolic(b, None));
    }

    let y = arc.extract(w, 18);
    let z = arc.extract(w + 18, 18);
    let g = arc.extract(w + 36, 4);
    let g2 = inst.scalars["E.jgap"].at(&[g]);
    let [src, dst] = [false, true].map(|b| inst.scalars["E.jkey"].at(&[y, z, g, Tm::bool(b)]));
    let f = Tm::bool(true);
    let b = Tm::bool(false);
    let effect = condition(
        code.target(i, false, g, y),
        code.target(i, true, g2, z),
        g.eqb(Tm::zero(4)),
        code.red(i, f, src),
        code.red(i, f, dst),
        code.red(i, b, src),
        code.red(i, b, dst),
    );
    claim("Cv.Arc", arc, 1000, effect)
}

/// To prove a pair ban, invoke cut `index` targeting the banned pair.
pub(super) fn pair(s: &mut Session, right: bool, index: Tm) {
    s.cite(s.root(), duo(right), index);
    s.scan(s.ix());
}
