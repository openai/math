//! Reasons for explicit losses in edge tapes.
//!
//! Powers of two and field order match schema (first component low).

use super::*;
use crate::band_claims::Log;

/// Stream solver events into ledger logs, optionally restricted to
/// demanded rows in the second compilation pass.
pub(in super::super) fn record<'a>(
    p: &mut Pack<'a>,
    pred: &str,
    tag: &str,
    (key, pay): (I, I),
    stream: impl Fn(&mut dyn FnMut(u128, u32, I)) + 'a,
    build: impl Fn(&mut Session, Tm) + 'a,
) {
    let name = format!("E.loss.{tag}");
    let mut n = 0;
    stream(&mut |_, _, _| n += 1);
    p.lazy_reason(
        pred,
        &name,
        n,
        move |mut ids| {
            let m = ids.map_or(n, |l| l.len());
            let mut log = Log {
                keys: Column::with_capacity(key, m),
                ranks: Column::with_capacity(RANK_W, m),
                payload: Column::with_capacity(pay, m),
            };
            let mut next = 0;
            stream(&mut |packed, s, data| {
                let i = next;
                next += 1;
                if let Some(is) = ids {
                    if is.first() != Some(&i) {
                        return;
                    }
                    ids = Some(&is[1..]);
                }
                log.push(
                    &Bv::from_fn(key, |i| (packed >> (64 * i)) as u64),
                    s as I,
                    &Bv::new(pay, data),
                );
            });
            log
        },
        move |s, t| {
            s.scan(s.ix());
            build(s, t);
        },
    );
}

pub(in super::super) fn sym(k: u128, y: u32) -> u128 {
    k | ((y as u128) << CODE)
}

pub(in super::super) const MARK: I = 6 + CTX;
const ZONE: I = 8;
const GAP: I = 4;

/// Bits for an edge mark.
pub(in super::super) fn mk_mark(n: Need) -> I {
    if n == WANT { 1 } else { ((n - 16) as I) << 5 }
}

fn static_facts(s: &mut Session, y: crate::band_claims::Atom) {
    let c = s.call(y, "E.SymStatic", Tm::zero(0));
    for i in c.guarded {
        s.activate(i);
    }
}

pub(super) fn register<'a>(
    p: &mut Pack<'a>,
    f: &'a EdgeData,
    k: &'a BandData,
    i: &crate::relational_rules::Instance,
) {
    play(p, f, &k.node);
    vote(p, f);
    drop::register(p, f, i);
    arcs(p, f, i);
}

fn play<'a>(p: &mut Pack<'a>, f: &'a EdgeData, n: &'a NodeData) {
    for as_sym in [true, false] {
        let (pred, name, width) = if as_sym {
            ("N.Sym", "PlaySelf", CTX + 10)
        } else {
            ("N.Pair", "Play", CTX + 10 + GAP + 10)
        };
        record(
            p,
            pred,
            name,
            (width, SP + 1 + 11),
            move |emit| {
                for &(i, s, ref rows) in &f.play {
                    let orientations = node::ori(n.entries[i as I].t);
                    for &(x, y, d) in rows {
                        if (d == 0) != as_sym {
                            continue;
                        }
                        let mut key = x as u128;
                        if !as_sym {
                            key |= ((d as u128) | (y as u128) << GAP) << 10;
                        }
                        let (sp, (r, g)) = orientations[x as I];
                        emit(i as u128 | key << CTX, s, sp | ((r | g.0 << 1) << SP));
                    }
                }
            },
            move |s, t| {
                let pair = if as_sym { s.project(s.root(), "N.sym_diag")[0] } else { s.root() };
                let c = s.call(pair, "E.Play", t);
                s.hint(crate::joins::Hint::Split(t.extract(SP, 1)));
                for i in c.guarded {
                    s.activate(i);
                }
                static_facts(s, c.atoms[0]);
                s.scan(c.witness);
                s.invoke_all(c.atoms);
            },
        );
    }
}

mod front;
use front::vote;

mod drop;

mod arc_consistency;
use arc_consistency::arcs;
