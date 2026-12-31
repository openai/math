//! Compile local logs to claims; solver independent geometry.

#[path = "factor.rs"]
mod factor;
use super::*;
use crate::band_claims::{Claim, Log, Pack, Session};
use crate::relational_algebra::{Bv, Column, Table, Tm};
use crate::relational_rules::Instance;
use contract::Pred;

pub(super) fn register<'a>(f: &'a NodeData, i: &'a Instance, r: &mut Pack<'a>) {
    hits(i, r);
    credits(f, r);
    losses(f, r, i.scalars.get("N.Gaps").map(|s| s.body));
    angle_support::register(r, i, "N", Box::new(Archive(f)));
}

/// Sparse whitelist for mask hits, independent of context.
fn hits(i: &Instance, r: &mut Pack) {
    const HIT: &str = "N.Covered";
    let vals = i.args.tables["treeMasks"].data();
    let mut keep: Vec<_> = vals
        .iter()
        .enumerate()
        .filter(|(_, b)| b.to_bool())
        .map(|(j, _)| ((j & 1023) << 24) + (j >> 10))
        .collect();
    keep.sort_unstable();
    let rows = Table::lit(Column::from_fn(34, keep.len(), |i| Bv::new(34, keep[i])));
    let x = r.schema().key(HIT);
    let claim = Claim {
        pred: HIT.into(),
        ix_w: 0,
        rank: Tm::zero(RANK_W),
        priority: 0,
        valid: Tm::bool(true),
        guard: x.extract(0, 24).ult(Tm::nat(24, vals.len() / 1024)),
        effect: rows.has(x),
    };
    r.add(HIT, claim, |s| {
        s.project(s.root(), "N.covered");
    });
    r.on(HIT, move |s, a| {
        let ix = s.cite(a, HIT, Tm::zero(0));
        s.activate(ix);
        // In Empty marker can be absent. Otherwise expect enabled.
        if s.pred(s.root()) != Pred::Has.name() {
            s.scan(rows.rank(a.key()));
        }
    });
}

/// Credit log uses μ descent for prior deficits at the same stamp.
fn credits(f: &NodeData, r: &mut Pack) {
    const DEF: &str = "N.Deficit";
    let mut log = Log::new(59, RANK_W, 24);
    for c in &f.trace.credits {
        let key = (c.ctx as I) | ((c.m as I) << 24) | ((c.g as I) << 48);
        log.push(&Bv::new(59, key), c.stamp as I, &Bv::new(24, c.cover as I));
    }
    credit(r, &log, DEF, "N.credit", Some("N.k_free"));
}

fn credit(r: &mut Pack, log: &Log, name: &'static str, rule: &'static str, k_free: Option<&str>) {
    let rows = r.sparse(name, log);

    let same = r.schema().key(name).eqb(Tm::var(59, 1));
    let mut claim = rows.claim(name, 1, same, Tm::bool(false));
    if rows.is_empty() {
        claim.valid = Tm::bool(false);
    }
    r.add(name, claim, move |s| {
        if rows.is_empty() {
            return;
        }
        let a = s.root();
        s.scan(rows.keys.rank(s.ix()));
        let atoms = s.call(a, rule, rows.payload(s.ix())).atoms;
        s.invoke_all(atoms);
    });
    if let Some(k) = k_free {
        r.project(k);
    }
    if !rows.is_empty() {
        r.on(name, move |s, a| {
            s.cite(a, name, a.key());
        });
    }
}

fn pair_loss(row: u32) -> bool {
    (row >> 10) & 15 != 0
}

/// Iterate through slices for one kind of reason.
fn batches(f: &NodeData, why: u32) -> impl Iterator<Item = (&Batch, &[u32])> {
    let mut j = 0;
    f.trace.batches.iter().filter_map(move |b| {
        let lo = j;
        j += b.n as I;
        if b.why != why {
            return None;
        }
        Some((b, &f.trace.rows[lo..j]))
    })
}

fn accepts(p: Pred, row: u32) -> bool {
    match p {
        Pred::Sym => !pair_loss(row),
        Pred::Pair => pair_loss(row),
        _ => true,
    }
}

fn losses<'a>(f: &'a NodeData, r: &mut Pack<'a>, gaps: Option<Tm>) {
    let mut add = |p: Pred, tag: &str, why: u32, w: I| {
        let len =
            batches(f, why).map(|(_, xs)| xs.iter().filter(|&&x| accepts(p, x)).count()).sum();
        let name = format!("N.Loss.{tag}.{}", p.name().strip_prefix("N.").unwrap());
        let rows = r.prev().map_or(len, |d| d.len(&name));
        if let Some(gaps) = gaps
            && why == FIND
            && rows >= 1000
        {
            factor::seek(r, &name, matches!(p, Pred::Sym), gaps);
        }
        r.lazy_reason(
            p.name(),
            &name,
            len,
            move |ids| {
                let mut log = Log::new(p.width(), RANK_W, w);
                let mut row = 0usize;
                for (b, xs) in batches(f, why) {
                    for x in xs.iter().copied().filter(|&x| accepts(p, x)) {
                        if ids.is_none_or(|is| is.get(log.keys.len()) == Some(&row)) {
                            let i = if matches!(p, Pred::Sym) { x & 1023 } else { x };
                            let key = (b.ctx as I) | ((i as I) << 24);
                            log.push(
                                &Bv::new(p.width(), key),
                                b.stamp as I,
                                &Bv::new(w, b.payload as I),
                            );
                        }
                        row += 1;
                    }
                }
                log
            },
            move |s, payload| build(s, payload, p, why),
        );
    };

    for p in [Pred::Sym, Pred::Pair] {
        add(p, "rotate", TURN, 11);
        add(p, "no", NO, 35);
        add(p, "pad", HUSH, 2);
        add(p, "seek", FIND, 24);
        add(p, "angular", SWEEP, 32);
    }
    add(Pred::Pair, "full", FULL, 48);
    add(Pred::Has, "empty", EMPTY, 24);
    add(Pred::Has, "spark", SPARK, 37);
    add(Pred::Has, "angular", DEAD, 32);
    add(Pred::Beat, "angular", NOTE, 32);
    if f.trace.batches.iter().any(|b| b.why == LEX) {
        add(Pred::Sym, "lex", LEX, 35);
        add(Pred::Pair, "lex", LEX, 35);
        lex(f, r);
    }
}

fn build(s: &mut Session, payload: Tm, p: Pred, why: u32) {
    s.scan(s.ix());
    let mut a = s.root();
    let unary = matches!(p, Pred::Sym);

    if why == FIND {
        let name = if unary { "N.seek_one" } else { "N.seek" };
        let call = s.call(a, name, payload);
        let n = if unary { 1 } else { 2 };
        for q in &call.atoms[..n] {
            s.project(*q, "N.pair_nonempty");
        }
        s.invoke_all(call.atoms);
    } else if matches!(why, SWEEP | DEAD | NOTE) {
        angle_support::ban(s, a, "N", payload);
    } else {
        let name = match why {
            SPARK => "N.spark",
            EMPTY => "N.presence",
            FULL => "N.capacity",
            NO => "N.flip",
            LEX => "N.bad_flip",
            TURN => "N.rotate",
            HUSH => "N.perturb",
            _ => unreachable!(),
        };
        if unary {
            a = s.project(a, "N.sym_diag")[0];
        }
        let atoms = s.call(a, name, payload).atoms;
        s.invoke_all(atoms);
    }
}

/// Each lex ban flips a no answer, challenging Bad on the strictly
/// preceding yes prefix. Bad will recurse through the prefix: at
/// each yes step, either the anchors witness this answer, or K
/// applies, or Lost is already banned by a credit.
///
/// Full mode: no separate Bad log; demand at (key, current rank).
/// Lex bans have priority 1, Bad 0, and Bad is allowed to recurse
/// via μ. Like some other internal claims, not a target for seeding
/// directly: expects arguments coming from an actual log row.
/// In compact mode we claim these negatives only at demanded
/// arguments, and have the usual obligation to prove them.
fn lex(f: &NodeData, r: &mut Pack) {
    let mut log = Log::new(59, RANK_W, 24);
    for (b, rows) in batches(f, LEX_YES) {
        let key = b.ctx as I | ((b.payload as I) << 24);
        log.push(&Bv::new(59, key), b.stamp as I, &Bv::new(24, rows[0] as I));
    }
    credit(r, &log, "N.Lost", "N.lost_credit", None);

    const BAD: &str = "N.Bad";
    let key = r.schema().key(BAD);
    let ix_w = key.w() + RANK_W;
    let ix = Tm::var(ix_w, 1);
    let demand = r.prev().map(|d| Table::lit(d.sorted(BAD, ix_w)));
    let valid = match demand {
        None => Tm::bool(true),
        Some(t) if t.n() == 0 => Tm::bool(false),
        Some(t) => t.has(ix),
    };
    let claim = Claim {
        pred: BAD.into(),
        priority: 0,
        ix_w,
        rank: ix.extract(key.w(), RANK_W),
        valid,
        guard: key.eqb(ix.extract(0, key.w())),
        effect: Tm::bool(false),
    };

    r.add(BAD, claim, move |s| {
        if let Some(t) = demand {
            if t.n() == 0 {
                return;
            }
            s.scan(t.rank(s.ix()));
        }
        let atoms = s.call(s.root(), "N.bad_walk", Tm::zero(0)).atoms;
        s.invoke_all(atoms);
    });
    r.on(BAD, |s, a| {
        let ix = Tm::pack(&[a.key(), s.rank()]);
        s.cite(a, BAD, ix);
    });
}

struct Archive<'a>(&'a NodeData);

impl angle_support::Archive for Archive<'_> {
    fn len(&self) -> I {
        self.0.trace.jobs.len()
    }

    fn stamp(&self, job: u32) -> Stamp {
        self.0.trace.jobs[job as I].stamp as Stamp
    }
    fn replay(&self, jobs: &[u32], callback: &mut dyn FnMut(u32, angle_support::Replay)) {
        for &job in jobs {
            let sweep = &self.0.trace.jobs[job as I];
            let ctx = sweep.ctx as I;
            let entries = &self.0.entries;
            let t = entries[ctx].t;
            let mut a = Dyads::new(t, &sweep.dom);
            let n = a.ps.len() + 1;
            let mut pos = 0;
            for i in 1..n {
                for j in 1..=i {
                    let x = sweep.pairs[pos];
                    pos += 1;
                    a.mat[i * n + j] = x;
                    a.mat[j * n + i] = pressure::negs(x);
                }
            }
            let mut twice = 0;
            let mut hit = vec![0; ty(t).p.len()];
            for (b, &m) in sweep.marks.iter().enumerate() {
                let e = &entries[m as I];
                if e.twice {
                    twice |= 1 << b;
                }
                for p in e.mask.iter() {
                    hit[p] |= 1 << b;
                }
            }
            callback(
                job,
                angle_support::Replay {
                    key: Bv::new(24, ctx),
                    job: angle_support::Job::Node(angle_support::Node {
                        t,
                        pair: &a,
                        tunes: &sweep.tunes,
                        marks: angle_support::Marks {
                            all: (1 << sweep.marks.len()) - 1,
                            twice,
                            hit: &hit,
                        },
                    }),
                    mark: Box::new(|b| Bv::new(24, sweep.marks[b] as I)),
                },
            );
        }
    }
}
