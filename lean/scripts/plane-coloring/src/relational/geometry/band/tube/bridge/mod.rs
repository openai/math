//! Bridge: primitive shot blockers sourced in prior edge losses.
//!
//! This is a compact-pass interface to the rest of Tube. A row
//! forbids a cube on (scene, shot), using one of a few reasons:
//!
//! * Both ports present: vote on a joint bans the projected ray.
//! * One port present: similar via a half-link.
//! * No ports: negative ray pair with the pin (on the unconditional
//!   link). Use a prior loss or cheap direct incompatibility.
//!
//! See proof/mod.rs for how this is certified.

use super::*;
use crate::band_claims::Claim;
use crate::relational_algebra::{Table, Tm};
use crate::relational_rules::Instance;

/// Primitive row input. Endpoint pairs in lane order, not cycle order.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Row {
    /// global atlas bar ID (o.r=false)
    pub bar: I,
    /// corner ports (encoded)
    pub p: [Option<I>; 2],
    /// encoded zone
    pub z: I,
    /// encoded corner pipes
    pub q: [I; 2],
    /// projected ray, global ID
    pub y: I,
    /// if both ports present: want gated joint
    pub gate: bool,
    /// site open stamp (index into prior availability)
    pub open: I,
}

pub const BRIDGE: &str = "T.Bridge";

/// Partial specification of four corners in a group of rows.
/// Four separate 1-bit mask columns, four value columns.
/// Values filled with 0 if not selected. All in atlas order.
#[derive(Clone, Copy)]
pub struct Partial {
    pub mask: [Table; 4],
    pub value: [Table; 4],
}

/// Public tables describing T.Bridge claim guard. Index is input row
/// order. Valid: ix.below(rank.n()). Rank each input.open+16.
/// Guard at ix: Bridge::guard. Predicate T.Sym. Effect false.
///
/// Two levels to amortize factorizations (e.g. mapping to caller's
/// codes can be done independently by port group and shot group).
/// Groups may be duplicated (e.g. different bar orientations).
#[derive(Clone, Copy)]
pub struct Bridge {
    /// Columns on input rows
    pub pg: Table, // port group index
    pub sg: Table, // shot group index
    pub rank: Table,
    /// Columns on port groups
    pub p: Partial,
    /// Columns on shot groups
    pub sq: Table,
    pub z: Table,
    pub q: Partial,
}

impl Partial {
    pub fn hit(self, i: Tm, corners: [Tm; 4]) -> Tm {
        Tm::all(&from_fn::<_, 4, _>(|j| {
            self.mask[j].row(i).not().or(corners[j].eqb(self.value[j].row(i)))
        }))
    }
}

impl Bridge {
    /// Guard in terms of pg, sg.
    pub fn hit(self, pg: Tm, sg: Tm, key: Tm) -> Tm {
        Tm::all(&[
            key.extract(0, SQ).eqb(self.sq.row(sg)),
            key.extract(SCENE, ZONE).eqb(self.z.row(sg)),
            self.p.hit(pg, from_fn(|j| key.extract(SQ + j * PORT, PORT))),
            self.q.hit(sg, from_fn(|j| key.extract(SCENE + ZONE + j * PIPE, PIPE))),
        ])
    }

    pub fn guard(self, ix: Tm, key: Tm) -> Tm {
        self.hit(self.pg.row(ix), self.sg.row(ix), key)
    }
}

mod layout;
mod proof;
use layout::*;

/// Register the demanded primitive bans. Compact only.
pub fn register<'a>(i: &'a Instance, p: &mut Register<'a>, rows: Vec<Row>) -> Bridge {
    assert!(p.prev().is_some());
    let plan = Plan::new(rows);
    let b = plan.tables();
    let ix = Tm::var(b.rank.bits(), 1);
    let key = Tm::var(SCENE + SHOT, 0);
    let claim = Claim {
        pred: "T.Sym".into(),
        ix_w: ix.w(),
        valid: ix.below(b.rank.n()),
        guard: b.guard(ix, key),
        effect: Tm::bool(false),
        rank: b.rank.row(ix),
        priority: 1,
    };
    proof::install(i, p, b, &plan, claim);
    b
}

fn tab<X>(xs: &[X], w: I, mut f: impl FnMut(&X) -> I) -> Table {
    Table::intern(crate::relational_algebra::Column::from_fn(w, xs.len(), |i| {
        let x = f(&xs[i]);
        assert!(crate::relational_algebra::bits(x) <= w);
        crate::relational_algebra::Bv::new(w, x)
    }))
}
