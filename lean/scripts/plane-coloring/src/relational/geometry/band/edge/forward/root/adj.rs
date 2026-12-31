//! Positive whitelist `E.AWL` (on E.Pair) of possible adjacent-slot
//! pairs on a spine.
//!
//! Token spine s low 7 bits, stamp t high 24 bits, rank t, priority
//! 103; t < INF (2^24−1). Used via retro custom: demand these tokens
//! during full retro; proof claims used only in compact.
//!
//! If `Pair(k,z,d,x)` holds on spine `s` with `d = 10`, then `z` is at +60°
//! from `x`. The pair of tables records that the key `(z,x,s)`, of widths
//! `(18,18,7)`, is present and that `t` precedes the death date in its row.
//!
//! At a demanded token, the surviving list (restricted to s and date
//! > t) is the static adjacency among rays alive past t
//! (see `rlist::death`) and not root-blocked as of t
//! (`EdgeData::root_pair(z,10,x,t+1)`). Between demands, times may
//! interpolate late. Each demanded token triggers an RWL demand,
//! plus demands on all root pair losses then applicable among
//! alive adjacent pairs. The list starts with what's minimally
//! required (activity at first demanded stamp per spine) and no more.
//!
//! As with other generator invariants, list accuracy isn't trusted;
//! claims require proofs. Here `.Start` certifies the initial superset,
//! `.End` refutes keys at finite expiration dates. These combine to
//! certify AWL at any time from initial through INF−1.

use super::*;
use crate::band_claims::{Claim, Pack};
use crate::relational_algebra::{Bv, Column, Proof, Table, Tm};
use crate::relational_rules::Instance;
use register::{LINK, SP, Y};

const INF: I = (1 << RANK_W) - 1;
const CAP: I = 1 << SP;
const KEY: I = Y + Y + SP;
const TOKEN: I = SP + RANK_W;

const PRED: &str = "E.Pair";
const RWL: &str = "E.RWL";
const AWL: &str = "E.AWL";

fn losses(f: &EdgeData, life: &Column, sp: I, lo: Stamp, mut emit: impl FnMut(I, I, Stamp, Stamp)) {
    let a = angle_support::adjacency();
    let l = &f.root.life;
    for x in a.spine[sp].clone() {
        let tx = life.word(x, 0) as I;
        if tx <= lo {
            continue;
        }
        for &z in &a.right[x] {
            let t = tx.min(life.word(z, 0) as I);
            if t > lo {
                let b = l.death(z, 10, x).map_or(INF, |(_, j)| l.steps[j].0);
                emit(z, x, b, t);
            }
        }
    }
}

fn tok(z: I, x: I) -> Bv {
    Bv::new(Y + 4 + Y, z | ((10 | (x << 4)) << Y))
}

type Window = Option<(Stamp, Stamp)>;

pub(super) fn register<'a>(p: &mut Pack<'a>, f: &'a EdgeData, i: &'a Instance) {
    if let Some(d) = p.prev() {
        let mut windows: Vec<Window> = vec![None; CAP];
        for x in d.sorted(AWL, TOKEN).iter() {
            let t = x.to_usize() >> SP;
            let w = &mut windows[x.to_usize() % CAP];
            w.get_or_insert((t, t)).1 = t;
        }
        compact(AWL, p, f, i, &windows);
    } else {
        let life = rlist::death(f).data();
        p.add(AWL, setup(p).public, |_| {});

        p.custom(AWL, move |_, bid, tokens| {
            let time = bid.rank.to_usize();
            let mut pairs = Column::new(Y + 4 + Y);
            for v in tokens.iter() {
                losses(f, &life, v.to_usize() % CAP, time, |z, x, b, _| {
                    if b <= time {
                        pairs.push(&tok(z, x));
                    }
                });
            }
            let mut out = vec![(RWL.into(), tokens.clone())];
            for name in BANS {
                out.push((name.into(), pairs.clone()));
            }
            out
        });
    }
}

struct Setup {
    s: Tm,
    angle: Tm,
    key: Tm,
    public: Claim,
}

fn setup(p: &Pack) -> Setup {
    let k = p.schema().key(PRED);
    let s = k.resize(SP);
    let angle = k.extract(LINK + Y, 4).eqb(Tm::nat(4, 10));
    let key = Tm::pack(&[k.extract(LINK, Y), k.extract(LINK + Y + 4, Y), s]);

    let ix = Tm::var(TOKEN, 1);
    let sp = ix.resize(SP);
    let t = ix.extract(SP, RANK_W);
    let top = Tm::nat(RANK_W, INF);
    let public = Claim {
        pred: PRED.into(),
        ix_w: TOKEN,
        rank: t,
        priority: 103,
        valid: t.ult(top).and(sp.ult(Tm::nat(SP, book().sp.len()))),
        guard: s.eqb(sp).and(angle),
        effect: Tm::bool(true),
    };
    Setup { s, angle, key, public }
}

pub(in super::super) fn compact<'a>(
    name: &str,
    p: &mut Pack<'a>,
    f: &EdgeData,
    i: &'a Instance,
    windows: &[Window],
) -> (Table, Table) {
    let Setup { s, angle, key, public } = setup(p);
    let sp = public.ix().resize(SP);
    let t = public.rank;
    let top = Tm::nat(RANK_W, INF);

    let life = rlist::death(f).data();
    let d = p.prev().unwrap();
    let mut starts = [INF; CAP];
    let mut keys = Column::new(KEY);
    let mut dates = Column::new(RANK_W);
    for (sp, &window) in windows.iter().enumerate() {
        let Some((lo, hi)) = window else {
            continue;
        };
        assert!(lo <= hi && hi < INF);
        starts[sp] = lo;
        losses(f, &life, sp, lo, |z, x, b, t| {
            // Use ray deaths through hi and root bans actually demanded.
            // Thus AWL exact at demand stamps: if both rays alive but
            // already root-blocked then retro demanded that earlier ban.
            let date = if b <= hi && b < t && BANS.iter().any(|n| d.contains(n, &tok(z, x))) {
                b
            } else if t <= hi {
                t
            } else {
                INF
            };
            if date <= lo {
                return;
            }
            keys.push(&Bv::new(KEY, z | ((x | (sp << Y)) << Y)));
            dates.push(&Bv::new(RANK_W, date));
        });
    }
    let base = format!("{name}.Start");
    let end = format!("{name}.End");
    let targets = [base.clone(), end.clone()];
    let keys = Table::lit(keys);
    let dates = Table::lit(dates);
    let start = Table::lit(Column::from_fn(RANK_W, CAP, |s| Bv::new(RANK_W, starts[s])));
    let low = start.row(sp);
    let row = keys.rank(key);
    let has = keys.has(key);
    let date = dates.row(row);

    p.add(
        name,
        Claim { valid: public.valid.and(t.ult(low).not()), effect: has.and(t.ult(date)), ..public },
        move |p| {
            let a = p.root();
            p.cite(a, &targets[0], sp);
            p.cite(a, &targets[1], row);
        },
    );
    p.certify_with(name, move |b| {
        let mut pf = Proof::new(&b.query().hyps());
        pf.le_lt_trans(low, t, top);
        pf.le_lt_trans(date, t, top);
        pf.prove(Tm::bool(false))
    });

    // Forbidden at its date.
    let v = Tm::var(keys.bits(), 1);
    let rank = dates.row(v);
    p.add(
        &end,
        Claim {
            pred: PRED.into(),
            ix_w: v.w(),
            rank,
            priority: 101,
            valid: v.below(keys.n()).and(rank.ult(top)),
            effect: Tm::bool(false),
            guard: keys.row(v).eqb(key).and(angle),
        },
        move |p| {
            let a = p.root();
            for sym in p.project(a, "E.pair_facts") {
                p.cite(sym, RWL, rank.app(s));
            }
            p.invoke_at(a, "E.RootBan");
            p.scan(v);
        },
    );

    // Initial whitelist, via the same static adjacencies as for joint
    // sweeping. Here also apply root losses, and include spine in key.
    let sp0 = Tm::var(SP, 1);
    let rank = start.row(sp0);
    angle_support::adj_base(p, i, &base, rank, rank.ult(top), has, true);
    (keys, dates)
}
