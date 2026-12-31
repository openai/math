//! Emit Air claims for certification. The solver trace supplies
//! hints; the claims themselves will be checked in lean.
//!

use super::*;
use crate::band_claims::{Atom, Claim, Log, Pack, Session};
use crate::relational_algebra::{Bv, Column, Table, Tm};

mod index;
mod jet;
mod ledger;
mod routes;

use index::{File, Rule};

// Codec widths
const CTX: I = 24;
const EPOCH: I = 24;
const MARK: I = 24;
const PORT: I = 35;
const TY: I = 2;
const PIPE: I = 12;
const GAP: I = 4;
const BOW: I = PIPE + GAP + PIPE;
const GI: I = 11;
const SPAN: I = 2;
const SQ: I = 18;
const IX: I = 2;
const ONE: I = EPOCH + SQ + IX + PORT;
const TWO: I = ONE + IX + PORT;

fn ctx(i: u32) -> Bv {
    Bv::new(CTX, i as I)
}
fn q(x: u64) -> Bv {
    Bv::new(PORT, x as I)
}
fn stamp(x: Stamp) -> Bv {
    Bv::new(RANK_W, x)
}
fn gidx(g: G) -> Bv {
    Bv::new(GI, g.0)
}
fn epoch(r: &Run) -> Bv {
    Bv::new(EPOCH, r.epoch)
}
fn sq_corner(id: I, u: I) -> Bv {
    Bv::pack(&[Bv::new(SQ, id), Bv::new(IX, u)])
}
fn none() -> Bv {
    Bv::zero(0)
}

struct Inputs<'a> {
    runs: &'a [Run],
    node: &'a NodeData,
    squares: &'a SquareData,
}

impl Inputs<'_> {
    fn bow(&self, i: u32, x: u32) -> Bv {
        let b = to_bow(x);
        let pipe = |p| Bv::new(PIPE, p + 1024 * self.node.entries[i as I].t);
        Bv::pack(&[pipe(b.p[0]), Bv::new(GAP, b.d), pipe(b.p[1])])
    }
}

pub(super) fn register(r: &mut Pack, k: &BandData) {
    if k.air.runs.is_empty() {
        return;
    }

    let input = Inputs { runs: &k.air.runs, node: &k.node, squares: &k.sq };
    let (flight, sight) = routes::register(r, &input);
    let jet = jet::register(r, &input, flight, sight);
    ledger::register(r, &input, jet);
}

fn forbid_two(s: &mut Session, a: Atom) {
    s.memo(a, "Sq.Two.bad");
}
