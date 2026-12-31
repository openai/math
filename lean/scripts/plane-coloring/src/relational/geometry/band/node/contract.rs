//! Node predicate hook contract.
//!
//! Each N.* predicate also has a ledger (same name). Any module can
//! register reasons in that ledger, exact key formats low bits first:
//!
//! * N.Has: ctx24
//! * N.Sym: ctx24 p10
//! * N.Pair: ctx24 p10 d4 q10; reversal equivalence
//! * N.Beat: ctx24 id20 rot3; rotation equivalence. Only on D/P types,
//!   per-type catalog ID (not global); rot=0 representative.
//!
//! Ledger hooks look up earlier bans with inheritance from ancestors.
//! The default N.Pair hook also accounts for N.Sym bans at either
//! endpoint. Every gap-zero loss of solver must be recorded as an
//! N.Sym ban (not just N.Pair!), if not already barred by projection.
//! The Beat hook similarly accounts for bans on any pair.
//!
//! These hooks are manually specialized to save repeated citations.
//! Don't extend the default hook sets for these predicates; add reasons
//! to ledgers instead.

use super::*;
use crate::band_claims::{Atom, Ledger, Pack, Session};
use crate::relational_algebra::Tm;
use crate::relational_rules::Instance;

#[derive(Clone, Copy)]
pub(super) enum Pred {
    Has,
    Sym,
    Pair,
    Beat,
}
use Pred::*;

impl Pred {
    pub fn name(self) -> &'static str {
        match self {
            Has => "N.Has",
            Sym => "N.Sym",
            Pair => "N.Pair",
            Beat => "N.Beat",
        }
    }
    pub fn width(self) -> I {
        24 + match self {
            Has => 0,
            Sym => 10,
            Pair => 24,
            Beat => 23,
        }
    }
}

pub(super) fn register(i: &Instance, r: &mut Pack) {
    for p in [Has, Sym, Pair, Beat] {
        ledger(i, r, p);
    }
    r.on(Has.name(), has);
    r.on(Sym.name(), |s, a| sym(s, a, true));
    r.on(Pair.name(), pair);
    r.on(Beat.name(), beat);
    memos(r);
}

fn ctx(k: Tm) -> Tm {
    k.extract(0, 24)
}
fn tune(k: Tm) -> Tm {
    k.extract(26, 72)
}
fn slot(j: I) -> Tm {
    Tm::nat(3, j)
}

fn ledger(i: &Instance, r: &mut Pack, p: Pred) {
    let name = p.name();
    let k = r.schema().key(name);
    let b = Tm::var(k.w(), 1); // ban key
    let target = ctx(b);

    let w = p.width();
    let code = Tm::var(w, 0);
    let n = ctx(code);
    let info = |key: Tm| i.scalars["N.TreeGet"].body.at(ctx(key));
    let ty = info(code).extract(0, 2);
    let q = |off| Tm::pack(&[code.extract(off, 10), ty]);

    let (decode, index, rule, play) = match p {
        Has => (n, Tm::zero(0), "N.has_up", target),
        Sym => (Tm::pack(&[n, q(24)]), k.extract(24, 10), "N.sym_up", target),
        Pair => {
            let decode = Tm::pack(&[n, q(24), code.extract(34, 4), q(38)]);
            let data = |key: Tm| (key.extract(24, 10), key.extract(36, 4), key.extract(40, 10));
            let (x, d, y) = data(k);
            let (u, e, _) = data(b);
            let forward = Tm::pack(&[x, d, y]);
            let reverse = Tm::pack(&[y, i.scalars["N.Flip"].body.at(d), x]);
            let index = forward.ult(reverse).mux(forward, reverse);
            let play = Tm::pack(&[target, x.eqb(u).and(d.eqb(e)).not()]);
            (decode, index, "N.pair_up", play)
        }
        Beat => {
            let lib = angle_support::TuneLib::new(i);
            let rot = |t, j| i.scalars["Six.rot"].at(&[t, j]);
            let gid = lib.global(ty, code.extract(24, 20));
            let ct = rot(lib.get(gid), code.extract(44, 3));
            let decode = Tm::pack(&[n, Tm::zero(2), ct, Tm::zero(8)]);
            let kt = tune(k);
            let mut step = slot(5);
            for j in (0..5).rev() {
                step = rot(kt, slot(j)).eqb(tune(b)).mux(slot(j), step);
            }
            (decode, lib.gid(kt), "N.beat_up", Tm::pack(&[target, step]))
        }
    };
    let lo = Tm::pack(&[info(k).extract(12, 24), index]);
    let hi = Tm::pack(&[info(k).extract(36, 24), index]);
    r.ledger(
        name,
        Ledger {
            pred: name.into(),
            decode: (w, decode),
            addr: lo,
            lo,
            hi,
            project: Some((rule.into(), play)),
            priority: 1,
            group: None,
        },
    );
}

fn has(s: &mut Session, a: Atom) {
    s.project(a, "N.has_proj");
    s.cite_ledger(a, Has.name());
}

fn sym(s: &mut Session, a: Atom, root: bool) {
    s.project(a, "N.SymOK");
    let h = s.project(a, "N.sym_proj")[0];
    if root {
        has(s, h);
    }
    s.cite_ledger(a, Sym.name());
}

fn pair(s: &mut Session, a: Atom) {
    let xs = s.project(a, "N.pair_proj");
    sym(s, xs[0], true);
    sym(s, xs[1], false);
    s.cite_ledger(a, Pair.name());
}
fn beat(s: &mut Session, a: Atom) {
    s.project(a, "N.beat_proj");
    s.project(a, "N.catalog");
    for i in 0..5 {
        let b = if i == 0 { a } else { s.call(a, "N.beat_shift", slot(i)).atoms[0] };
        for j in i + 1..6 {
            let q = s.call(b, "N.beat_pair", slot(j - i)).atoms[0];
            let xs = s.project(q, "N.pair_proj");
            if i == 0 {
                if j == 1 {
                    sym(s, xs[0], true);
                }
                sym(s, xs[1], false);
            }
            s.cite_ledger(q, Pair.name());
        }
    }
    s.cite_ledger(a, Beat.name());
}

/// Optional memo wrappers providing pure negative versions of the
/// default hook invocations at these priorities.
fn memos(r: &mut Pack) {
    const MS: &str = "N.MemoSym";
    const MP: &str = "N.MemoPair";

    r.weight.insert(MS.into(), 12);
    r.weight.insert(MP.into(), 22);

    r.memo(MS, Sym.name(), 4, |s| {
        let a = s.root();
        sym(s, a, true);
    });
    r.memo(MP, Pair.name(), 5, |s| {
        let a = s.root();
        for x in s.project(a, "N.pair_proj") {
            s.memo(x, MS);
        }
        s.cite_ledger(a, Pair.name());
    });
}
