//! Votes excluding a ray via extension to a current frontier port.

use super::*;
use crate::joins::factor::{Engine, Step};

const CLAIM: &str = "E.loss.Front";

pub(super) fn vote<'a>(p: &mut Pack<'a>, f: &'a EdgeData) {
    record(
        p,
        SYM,
        "Front",
        (CODE + Y, 1 + CTX + 1),
        move |emit| {
            for t in &f.tape {
                for &(k, s, e, r, w, ref ys) in &t.front {
                    let play = (r as I) | ((e as I) << 1) | ((w as I) << (CTX + 1));
                    for &y in ys {
                        emit(sym(k, y), s, play);
                    }
                }
            }
        },
        build,
    );
    retro::custom(p, f);
    p.certify_with_dynamic(CLAIM, |b| {
        crate::joins::factor::prove_dynamic(b.query(), |e| proof(e, b))
    });
}

/// Negative reasons / positive checkpoint. Tags double as filter order in support.
#[derive(Clone, Copy)]
enum Test {
    Base,
    Lease,
    Side,
    Joint,
    Tip,
    Slot,
    Reading,
}
use Test::*;

fn test(s: &mut Session, why: Test, apply: impl FnOnce(&mut Session)) {
    let i = s.query().rules.len();
    apply(s);
    for j in i..s.query().rules.len() {
        s.config().order.insert(j, why as i32);
    }
}

fn build(s: &mut Session, t: Tm) {
    let c = s.call(s.root(), "Vote", t);
    let [b, a, b_has, b_sym, tip, b_pair, j_has, j_sym]: [_; 8] = c.atoms.try_into().unwrap();
    test(s, Base, |s| s.memo(a, "E.MemoSym"));
    test(s, Lease, |s| s.invoke(b));
    test(s, Side, |s| s.memo(b_has, "E.NoPort"));
    test(s, Joint, |s| s.cite_ledger(j_has, HAS));
    test(s, Tip, |s| s.memo(tip, "N.MemoSym"));
    test(s, Slot, |s| s.memo(b_pair, "N.MemoPair"));
    test(s, Reading, |s| s.cite_ledger(b_sym, SYM));
    test(s, Reading, |s| s.cite_ledger(j_sym, SYM));
}

fn tests(q: &crate::joins::Query, why: Test) -> Vec<I> {
    (0..q.rules.len()).filter(|i| q.cfg.order[i] == why as i32).collect()
}

/// Peel off vote parameters one field at a time (whitelist index,
/// gate and rank at once). Each refinement enables some tests against
/// candidate ports.
struct Keys {
    b: Tm,
    lease: Tm,
    levels: Vec<(Tm, Test)>,
}

fn keys(d: &crate::band_claims::Builder) -> Keys {
    let w = d.calls().iter().find(|c| c.rule == "Vote").unwrap().witness;
    let b = w.resize(PORT);
    let a = w.extract(PORT, PORT);
    let gate = w.extract(PORT * 2, 32);
    let delta = w.extract(PORT * 2 + 32, 4);
    let z = w.extract(PORT * 2 + 36, 12);
    let y = d.key().extract(LINK, Y);

    // The Lease token gives epoch, spine and side.
    let q = d.query();
    let lease = q.rules[tests(q, Lease)[0]].key;
    let group = lease.app(gate).app(d.rank());

    Keys {
        b,
        lease,
        levels: vec![(group, Side), (a, Joint), (z, Tip), (delta, Slot), (y, Reading)],
    }
}

fn proof(e: &mut Engine, d: &crate::band_claims::Builder) -> Step {
    // Left relation of demanded votes.
    let v = e.scan(d.ix())?;
    let q = d.query();
    let v = e.filter_dynamic(&v, &tests(q, Base))?;

    // Extension candidates.
    let lease = q.rules[tests(q, Lease)[0]];
    e.learn(&v, lease.guard)?;
    e.touch(&[lease.effect])?;
    let pos = Tm::postorder([lease.effect])
        .into_iter()
        .find(|t| matches!(t.node(), crate::relational_algebra::Node::Rank(..)))
        .unwrap();
    let mut r = e.scan(pos)?;

    // At each level join prefixes with surviving candidates
    // then prune by an applicable test.
    let Keys { b, lease, levels } = keys(d);
    let mut prev = None;
    for (field, why) in levels {
        let t = prev.map_or(field, |p: Tm| p.app(field));
        let next = e.distinct(&v, &[t])?;
        let join = if let Some(k) = prev {
            e.join(&r, &next, &[k])?
        } else {
            e.join(&next, &r, &[lease])?
        };
        let rows = e.select(&join, &[t, b])?;
        r = e.filter_dynamic(&rows, &tests(q, why))?;
        prev = Some(t);
    }
    Ok(())
}

mod retro;
