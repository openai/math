//! Cycle/beam certificate and hearing retrograde.
//!
//! `loss` registers the ledger consumers of tube constraints:
//! restrictions sent to square voting and direct edge hearing losses.
//! After choosing an anchor and trying the square-any ledger, each loss
//! reduces to excluding a set of partial assignments. In full retro we
//! dispatch these assignments to a local planner, intrinsically over the
//! four corners of this job's square. At its leaves are requests for the
//! more expensive work of `inner`.

use super::*;
use crate::band_claims::{Atom, Claim, Session};
use crate::relational_algebra::{Bv, Column, Table, Tm};
use std::collections::BTreeSet;

mod assign;
mod local;
mod loss;

const CORNER: I = 2;
const ONE: I = EPOCH + SQ + CORNER + PORT;
const TWO: I = ONE + CORNER + PORT;

/// Request key of `T.Assign`
const REQUEST: I = EPOCH + 4 + SCENE + 1 + BAR + RAY;

const BAD_ONE: &str = "Sq.One.bad";
const BAD_TWO: &str = "Sq.Two.bad";
const NEXT: &str = "Sq.wl_next";

pub(super) fn register<'a>(
    f: &'a TubeData,
    _k: &'a BandData,
    i: &'a crate::relational_rules::Instance,
    p: &mut Register<'a>,
    keys: Keys,
) {
    assign::register(f, p, keys);
    loss::register(f, i, p);
}

/// At local-dispatch boundary, using global (atlas) indices
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Request {
    epoch: I,
    sq: I,
    ports: [Option<I>; 4],
    vote: Option<(I, I)>,
}

impl Request {
    fn encode(self) -> Bv {
        let [a, b, c, d] = self.ports.map(|x| Bv::new(PORT, x.unwrap_or_default()));
        let mask = (0..4).map(|u| (self.ports[u].is_some() as I) << u).sum();
        let (t, y) = self.vote.unwrap_or_default();
        Bv::pack(&[
            Bv::new(EPOCH, self.epoch),
            Bv::new(4, mask),
            Bv::new(SQ, self.sq),
            a,
            b,
            c,
            d,
            Bv::bool(self.vote.is_some()),
            Bv::new(BAR, t),
            Bv::new(RAY, y),
        ])
    }
    fn decode(key: Bv) -> Self {
        let mut off = 0;
        let mut read = |w: I| -> I {
            off += w;
            key.extract(off - w, w).to_usize()
        };
        let epoch = read(EPOCH);
        let mask = read(4);
        let sq = read(SQ);
        let ports = from_fn(|u| (mask >> u & 1 != 0).then_some(read(PORT)));
        let vote = (read(1) != 0).then(|| (read(BAR), read(RAY)));
        let r = Self { epoch, sq, ports, vote };
        assert_eq!(r.encode(), key);
        r
    }
    fn one(self, u: I) -> Bv {
        Bv::pack(&[
            Bv::new(EPOCH, self.epoch),
            Bv::new(SQ, self.sq),
            Bv::new(CORNER, u),
            Bv::new(PORT, self.ports[u].unwrap()),
        ])
    }
    fn two(self, u: I, v: I) -> Bv {
        Bv::pack(&[self.one(u), Bv::new(CORNER, v), Bv::new(PORT, self.ports[v].unwrap())])
    }
}
