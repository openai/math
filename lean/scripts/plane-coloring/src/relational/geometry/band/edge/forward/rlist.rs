//! Positive whitelist for rays on each spine (the R-level frontier).
//!
//! For the claim `E.RWL` on `E.Sym(k,y)`, the token contains a spine `sp`
//! in its low 7 bits and a stamp `t` in its high 24 bits. The claim has rank
//! `t` and priority 4. It applies when `k.sp = sp` and `t < bound[sp]`.
//!
//! The claim asserts `t < death[y]`. The 24-bit [death] table records the stamp
//! when `vote_r` removes each ray, or `2^24 - 1` if the ray survives. After
//! stamp `t` and before the next `vote_r`, a ray belongs to `lane.rays` exactly
//! when it is on the lane's spine and satisfies `t < death[y]`.
//!
//! This is untrusted certificate generation. In particular, interpretation
//! via solver state is purely heuristic; if a loss can't be justified we'll
//! simply fail at certification.

use super::register::{LINK, SP, SYM, Y};
use super::*;
use crate::band_claims::{Claim, Pack};
use crate::relational_algebra::{Bv, Column, Proof, Table, Tm};

const INF: I = (1 << RANK_W) - 1;
const SP_MAX: I = 1 << SP;
const BAN: &str = "E.RDrop";
const RWL: &str = "E.RWL";

/// Sorted finite losses per spine, (stamp, ray id).
type Losses = Vec<Vec<(I, I)>>;

fn read(f: &EdgeData) -> (Table, Losses) {
    // Every actual removal in vote_r logged in front as ban with R key.
    // A previous vote_h log entry could also have R key if the "half"
    // is root. Such a loss might not remove immediately in vote_r
    // (but does if this root is the only port on its side, as expected).
    // Use maximum stamp among applicable log entries.
    let mut died = vec![None; rays().len()];
    for (sp, tape) in f.tape.iter().enumerate() {
        let root = L::root(sp).pack();
        for &(k, stamp, _, _, _, ref ys) in &tape.front {
            if k == root {
                assert!((stamp as I) < INF);
                for &y in ys {
                    let old = &mut died[y as I];
                    *old = (*old).max(Some((stamp as I, sp)));
                }
            }
        }
    }

    let d = Column::from_fn(RANK_W, died.len(), |y| Bv::new(RANK_W, died[y].map_or(INF, |a| a.0)));
    let mut losses = vec![vec![]; SP_MAX];
    for (y, v) in died.into_iter().enumerate() {
        if let Some((t, sp)) = v {
            losses[sp].push((t, y));
        }
    }
    for v in &mut losses {
        v.sort_unstable();
    }
    (Table::intern(d), losses)
}

/// Interned; recomputed (linear-ish time).
pub fn death(f: &EdgeData) -> Table {
    read(f).0
}

const RULE_IX: I = RANK_W + SP;
fn bounds(p: &Pack) -> Table {
    let mut ends = [INF; SP_MAX];
    if let Some(d) = p.prev() {
        ends.fill(0);
        for v in d.sorted(RWL, RULE_IX).iter() {
            let n = v.word(0) as I;
            let t = n >> SP;
            let sp = n & (SP_MAX - 1);
            ends[sp] = ends[sp].max(t + 1);
        }
    }
    Table::intern(Column::from_fn(RANK_W, SP_MAX, |i| Bv::new(RANK_W, ends[i])))
}

const DROP_IX: I = Y + SP;

pub(super) fn register(p: &mut Pack, f: &EdgeData) {
    let k = p.schema().key(SYM);
    let y = k.extract(LINK, Y);
    let lane = k.resize(SP);
    let (d, losses) = read(f);
    let ends = bounds(p);

    // Internal interface: for each (sp,y) with deletion before
    // spine-specific bound, forbid the occurrence (at ANY link with
    // that spine). Rank is death(y) itself. Prove via projecting to
    // R and the usual ledger. The spine can be inferred by E.SymStatic.
    let z = Tm::var(DROP_IX, 1);
    let sp = z.resize(SP);
    let bar = z.extract(SP, Y);
    let rank = d.row(bar);
    p.add(
        BAN,
        Claim {
            pred: SYM.into(),
            ix_w: DROP_IX,
            rank,
            priority: 3,
            valid: rank.ult(ends.row(sp)),
            guard: y.eqb(bar).and(lane.eqb(sp)),
            effect: Tm::bool(false),
        },
        move |s| {
            s.project(s.root(), "E.SymStatic");
            let a = s.call(s.root(), "E.SymSlice", Tm::zero(3)).atoms[0];
            s.cite_ledger(a, SYM);
            s.scan(y);
        },
    );

    // RWL follows by citation and unsigned-order reasoning.
    let z = Tm::var(RULE_IX, 1);
    let sp = z.resize(SP);
    let stamp = z.extract(SP, RANK_W);
    let death = d.row(y);
    let top = ends.row(sp);
    p.add(
        RWL,
        Claim {
            pred: SYM.into(),
            ix_w: RULE_IX,
            rank: stamp,
            priority: 4,
            valid: stamp.ult(top),
            guard: lane.eqb(sp),
            effect: stamp.ult(death),
        },
        move |s| {
            s.cite(s.root(), BAN, y.app(sp));
        },
    );
    p.certify_with(RWL, move |b| {
        let mut pf = Proof::new(&b.query().hyps());
        pf.project(y, sp);
        pf.le_lt_trans(death, stamp, top);
        pf.prove(Tm::bool(false))
    });

    // For each query in retro it suffices to demand RDrop tokens on this
    // spine stamped up to the requested stamp. (Off-spine is automatically
    // refuted by SymStatic.) To avoid repeating this work expand recursively
    // at the last strictly earlier event.
    p.custom(RWL, move |_, bid, tokens| {
        let stamp = bid.rank.word(0) as I;
        let mut here = Column::new(DROP_IX);
        let mut earlier = Column::new(RULE_IX);
        for v in tokens.iter() {
            let sp = v.word(0) as I & (SP_MAX - 1);
            let ys = &losses[sp];
            let p = ys.partition_point(|&(t, _)| t < stamp);
            for &(t, y) in &ys[p..] {
                if t != stamp {
                    break;
                }
                here.push(&Bv::new(DROP_IX, (y << SP) + sp));
            }
            if p != 0 {
                earlier.push(&Bv::new(RULE_IX, (ys[p - 1].0 << SP) + sp));
            }
        }
        vec![(BAN.into(), here), (RWL.into(), earlier)]
    });
}
