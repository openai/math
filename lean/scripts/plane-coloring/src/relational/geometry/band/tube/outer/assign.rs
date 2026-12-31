//! Negative assignment claims.
//!
//! The local replay asks for assignment bans recursively using a split
//! (add a corner); only the requests actually split become a claim.
//! Whenever refuting an assignment we can cite any immediate blocker,
//! or cite the split claim for that assignment or any projection.

use super::*;

const PRED: &str = "T.Assign";

/// Full retro, abstracting over a whole local replay.
const DISPATCH: &str = "T.dispatch";

/// Compact only: input to a split.
const SPLIT: &str = "T.split";

const IW: I = RANK_W + REQUEST;

/// Remember the plan used at dispatch time. This way compact can
/// use demand from multiple custom dispatch batches (possibly
/// overlapping; different runs may choose different proofs).
const PLAN: &str = "T.save_splits";
const PW: I = REQUEST + JOB + 6 + 2 * CORNER;

/// Called by loss builders. Refute assignment `a`. `pre` phase pre stamp.
pub(super) fn reject(s: &mut Session, a: Atom, pre: Tm) {
    if s.pack().prev().is_some() {
        s.invoke_at(a, SPLIT);
    } else {
        s.cite(a, DISPATCH, a.key().app(pre));
    }
}

/// Batch replay by site.
fn run(
    jobs: &[Site],
    ids: &HashMap<(I, I), I>,
    tokens: &Column,
    mut visit: impl FnMut(Site, local::Replay),
) {
    let mut groups = BTreeMap::<I, Vec<Request>>::new();
    for ix in tokens.iter() {
        let pre = ix.extract(0, RANK_W).to_usize();
        let r = Request::decode(ix.extract(RANK_W, REQUEST));
        let id = ids[&(pre, r.sq)];
        groups.entry(id).or_default().push(r);
    }

    // Batch to limit transient memory. Collects outputs in deterministic order.
    let mut work: Vec<_> = groups.into_iter().collect();
    let mut splits = 0;
    let mut trials = 0usize;
    let mut asks = [0usize; 10];
    for batch in work.chunks_mut(512) {
        let out = par(batch, || (), |_, _, (id, rs)| local::replay(jobs[*id], rs));
        for ((id, _), replay) in batch.iter().zip(out) {
            splits += replay.splits.len();
            for v in replay.splits.values() {
                trials += v.3;
            }
            for q in &replay.ask {
                let n = q.base.iter().filter(|v| v.is_some()).count();
                asks[5 * q.vote.is_some() as I + n] += 1;
            }
            visit(jobs[*id], replay);
        }
    }
    eprintln!(
        "tube outer seeds {} jobs {} splits {splits} trials {trials} inner {asks:?}",
        tokens.len(),
        work.len()
    );
}

/// WL next token.
const NW: I = RANK_W + SQ + 2 * CORNER + PORT;

fn full<'a>(p: &mut Register<'a>, jobs: Vec<Site<'a>>, ids: HashMap<(I, I), I>) {
    // This synthetic demand captures all losses for a phase at once,
    // including assignments arising from hearing. In compact proof
    // generation we do not assume this claim: we refute the assignment
    // by concrete citations.
    let key = p.schema().key(PRED);
    let ix = Tm::var(IW, 1);
    let pre = ix.resize(RANK_W);
    p.add(
        DISPATCH,
        Claim {
            pred: PRED.into(),
            ix_w: IW,
            rank: pre.sub(Tm::nat(RANK_W, 1)),
            priority: 0,
            valid: Tm::bool(true),
            guard: key.eqb(ix.extract(RANK_W, REQUEST)),
            effect: Tm::bool(false),
        },
        |_| {},
    );

    p.add(
        PLAN,
        Claim {
            pred: PRED.into(),
            ix_w: PW,
            rank: Tm::nat(RANK_W, 0),
            priority: 0,
            valid: Tm::bool(true),
            guard: Tm::bool(false),
            effect: Tm::bool(false),
        },
        |_| {},
    );
    p.custom(PLAN, |_, _, _| vec![]);

    p.custom(DISPATCH, move |_, _, tokens| {
        let mut one = BTreeSet::new();
        let mut two = BTreeSet::new();
        let mut next = BTreeSet::new();
        let mut asks = Column::new(inner::WIDTH);
        let mut plan = Column::new(PW);
        run(&jobs, &ids, tokens, |site, replay| {
            let stamp = Bv::new(RANK_W, site.phase.snap.open);
            for (r, u) in replay.one {
                one.insert(r.one(u).app(&stamp));
            }
            for (r, i) in replay.two {
                let [u, v] = ends(i);
                two.insert(r.two(u, v).app(&stamp));
            }
            for (r, (h, u, v, _)) in replay.splits {
                assert!(h < 63);
                plan.push(&Bv::pack(&[
                    r.encode(),
                    Bv::new(JOB, site.id),
                    Bv::new(6, h),
                    Bv::new(CORNER, u),
                    Bv::new(CORNER, v),
                ]));
                next.insert(Bv::pack(&[
                    stamp.clone(),
                    Bv::new(SQ, r.sq),
                    Bv::new(CORNER, u),
                    Bv::new(CORNER, v),
                    Bv::new(PORT, r.ports[u].unwrap()),
                ]));
            }
            for q in replay.ask {
                asks.push(&q.encode(site.id));
            }
        });

        fn col(w: I, set: BTreeSet<Bv>) -> Column {
            let mut a = Column::with_capacity(w, set.len());
            for x in set {
                a.push(&x);
            }
            a
        }
        vec![
            (BAD_ONE.into(), col(RANK_W + ONE, one)),
            (BAD_TWO.into(), col(RANK_W + TWO, two)),
            (NEXT.into(), col(NW, next)),
            (inner::BAN.into(), asks),
            (PLAN.into(), plan),
        ]
    });
}

/// Compact split-negative table, exact assignment key.
fn compact(p: &mut Register, jobs: &[Site]) {
    let mut rows = vec![];
    for b in p.prev().unwrap().sorted(PLAN, PW).iter() {
        let r = b.extract(0, REQUEST);
        let phase = jobs[b.extract(REQUEST, JOB).to_usize()].phase;
        let rank = phase.pre - 64 + b.extract(REQUEST + JOB, 6).to_usize();
        rows.push((r, rank, phase.snap.open, b.extract(PW - 2 * CORNER, 2 * CORNER).to_usize()));
    }
    rows.sort_unstable();
    // Earliest ban for each key suffices.
    rows.dedup_by(|a, b| a.0 == b.0);
    let n = rows.len();
    let table = Table::lit(Column::from_fn(REQUEST, n, |i| rows[i].0.clone()));
    let rank = Table::lit(Column::from_fn(RANK_W, n, |i| Bv::new(RANK_W, rows[i].1)));
    let stamp = Table::lit(Column::from_fn(RANK_W, n, |i| Bv::new(RANK_W, rows[i].2)));
    let play = Table::lit(Column::from_fn(2 * CORNER, n, |i| Bv::new(2 * CORNER, rows[i].3)));
    let key = p.schema().key(PRED);
    let ix = Tm::var(table.bits(), 1);
    p.add(
        SPLIT,
        Claim {
            pred: PRED.into(),
            ix_w: table.bits(),
            rank: rank.row(ix),
            priority: 0,
            valid: ix.below(n),
            guard: key.eqb(table.row(ix)),
            effect: Tm::bool(false),
        },
        move |s| {
            if n == 0 {
                return;
            }
            s.scan(ix);
            let v = s.call(s.root(), "T.assign_next", play.row(ix)).atoms;
            square::use_next(s, v[0], stamp.row(ix)).scan(s);
            s.invoke_at(v[1], SPLIT);
        },
    );

    p.on_group(PRED, SPLIT, move |s, a| {
        // Domain/pair-list deficit
        for u in 0..4 {
            let b = s.call(a, "T.assign_idx", Tm::nat(CORNER, u)).atoms[0];
            s.memo(b, BAD_ONE);
        }
        for i in 0..4 {
            let [u, v] = ends(i);
            let b = s.call(a, "T.assign_edge", Tm::nat(2 * CORNER, u | (v << CORNER))).atoms[0];
            s.memo(b, BAD_TWO);
        }
        // Inner blockers
        for mask in 0..16 {
            for b in s.call(a, "T.assign_part", Tm::nat(4, mask)).atoms {
                s.invoke_at(b, inner::BAN);
            }
        }
        if n != 0 {
            let choose = table.rank(key);
            // Every split core fixes at least one and omits at least one corner.
            for mask in 1..15 {
                for b in s.call(a, "T.assign_less", Tm::nat(4, mask)).atoms {
                    s.cite_dynamic(b, SPLIT, choose);
                }
            }
        }
    });
}

pub(super) fn register<'a>(f: &'a TubeData, p: &mut Register<'a>, _keys: Keys) {
    let jobs = f.jobs();
    if p.prev().is_some() {
        return compact(p, &jobs);
    }
    let ids = jobs.iter().map(|t| ((t.phase.pre, t.job.data.sq), t.id)).collect();
    full(p, jobs, ids);
}
