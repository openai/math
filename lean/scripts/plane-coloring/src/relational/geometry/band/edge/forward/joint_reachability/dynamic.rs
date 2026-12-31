//! For each joint_reachability loss, exclude its learned clause's outlets using
//! earlier losses. Token is the job; cases are (job, outlet). No
//! iteration over cuts, static joint arcs, or states is needed here.

use super::*;
use crate::relational_algebra::{DHashMap, Program};

const A: &str = "Cv.A";
const PRED: &str = "E.Pair";
const RAY: &str = "E.MemoSym";
const NOTE: &str = "N.MemoPair";

pub(super) fn register(
    p: &mut Pack,
    _: &BandData,
    _: &crate::relational_rules::Instance,
    cl: Cl,
    jobs: Jobs,
    _: &IR,
) {
    let k = p.schema().key(PRED);
    let ky = k.resize(LINK + Y);
    let d = k.extract(LINK + Y, 4);
    let x = k.extract(LINK + Y + 4, Y);
    let ix_w = jobs.w;
    let j = Tm::var(ix_w, 1);
    let c = jobs.c(j);
    let anchor = cl.y(c).app(jobs.k(j));
    let rank = jobs.ranks.row(j);
    let prof = cl.profile;
    let tests = prof.tests(c, x, d);
    let keys = prof.keys(c, x, d);

    // The ray or either node pair may already be lost.
    p.add(
        A,
        Claim {
            pred: PRED.into(),
            priority: 500,
            ix_w,
            rank,
            valid: jobs.valid(j),
            guard: ky.eqb(anchor),
            effect: cl.outlet(c, x, d).not(),
        },
        |s| {
            let x = s.project(s.root(), "E.pair_facts")[1];
            s.memo(x, RAY);
            for r in [false, true] {
                let a = s.call(s.root(), "E.pair_port", Tm::bool(r)).atoms[0];
                s.memo(a, NOTE);
            }
        },
    );

    p.certify_with_dynamic(A, move |b| {
        let q = b.query();
        crate::joins::factor::prove_dynamic(q, |e| {
            e.focus(&q.pos[..3]);
            let jobs = e.scan(j)?;
            for r in 0..4 {
                e.branch(tests[r], |e| {
                    let outlets = e.scan(prof.keys[r].rank(keys[r]))?;
                    let cases = e.join(&jobs, &outlets, &[c])?;
                    let atom =
                        if r < 2 { b.calls()[1 + r].atoms[0] } else { b.calls()[0].atoms[1] };
                    let dyns: Vec<_> = q
                        .cfg
                        .dynamic
                        .keys()
                        .copied()
                        .filter(|&j| {
                            r == 3
                                || matches!(b.origins()[j],
                        crate::band_claims::Origin::Claim(a,_,_) if a==atom)
                        })
                        .collect();
                    e.filter_dynamic(&cases, &dyns)?;
                    Ok(())
                })?;
            }
            Ok(())
        })
    });
}

/// Find sufficient earlier losses, distinct work per key (memoizes
/// blockers). Prefer citing Node pair losses.
pub(super) fn retro(
    p: &Pack,
    _: &BandData,
    _: &crate::relational_rules::Instance,
    ir: &IR,
) -> Reply {
    let Some(job) = ir.jobs.first() else {
        return vec![];
    };
    let rank = job.rank;

    let mut rows = vec![];
    for job in &ir.jobs {
        let c = &ir.clauses[job.c];
        assert_eq!(job.rank, rank);
        for &(x, d) in &c.outlets {
            rows.push((job.k.pack(), small(c.y), small(x), small(d)));
        }
    }

    let mut replies = vec![];
    let r = Bv::new(p.rank_w(), rank as I);
    for end in [Some(0), Some(1), None] {
        if rows.is_empty() {
            break;
        }
        let name = if end.is_none() { RAY } else { NOTE };
        let memo = p.problem().claim(name);
        let w = memo.ix_w - p.rank_w();
        let mut seen = DHashMap::default();
        let mut tokens = Column::new(memo.ix_w);
        let index: Vec<_> = rows
            .iter()
            .map(|&(k, y, x, d)| {
                let key = index_of(k, y, x, d, end);

                *seen.entry(key).or_insert_with(|| {
                    tokens.push(&Bv::from_fn(w, |i| (key >> (64 * i)) as u64).app(&r));
                    tokens.len() - 1
                })
            })
            .collect();
        drop(seen);

        // Valid memo token means it bans the key at this rank.
        let prog = Program::new(&[memo.ix()], &[memo.valid]);
        let out = prog.eval(tokens.len(), &[&tokens]);
        let yes = |i| out[0].word(i, 0) != 0;
        let mut it = index.into_iter();
        rows.retain(|_| !yes(it.next().unwrap()));

        let wins: Vec<_> = (0..tokens.len()).filter(|&i| yes(i)).collect();
        replies.push((name.to_owned(), tokens.select(&wins)));
    }
    if let Some(row) = rows.first() {
        panic!("convoy outlet not excluded before loss (rank {rank}): {row:?}");
    }
    replies
}

fn index_of(k: u128, y: u32, x: u32, d: u32, end: Option<I>) -> u128 {
    let rays = rays();
    match end {
        None => k | ((x as u128) << LINK),
        Some(i) => {
            let k = L::unpack(k);
            let a = k.p[i];
            let t = book().sp[k.sp][i].t;
            let pipe = |z: u32| (t << 10) | a.g.p(t, rays[z as I].q[i]);
            (a.i | pipe(y) << CTX | a.g.gap(d as I) << (CTX + 12) | pipe(x) << (CTX + 16)) as u128
        }
    }
}

/// Widen outlet sets by projected labels that are payable uniformly
/// across all jobs of an owner via one endpoint memo, or ray memo.
#[derive(Clone, Copy)]
pub(super) struct Profile {
    // 0/1: (x.pipe,d), paid by endpoint cited Note.
    // 2: x, paid by Ray.
    // 3: literal (x,d), paid heterogeneously.
    keys: [Table; 4],
    q: Tm,
}
const WIDTH: [I; 4] = [16, 16, Y, Y + 4];

impl Profile {
    pub(super) fn port(self, x: Tm, j: I) -> Tm {
        crate::band_claims::sub(&[x, Tm::bool(j == 1)])(self.q)
    }

    pub(super) fn projected(self) -> [Table; 2] {
        self.keys[..2].try_into().unwrap()
    }
    fn keys(self, c: Tm, x: Tm, d: Tm) -> [Tm; 4] {
        [self.port(x, 0).app(d), self.port(x, 1).app(d), x, x.app(d)].map(|v| c.app(v))
    }

    pub(super) fn tests(self, c: Tm, x: Tm, d: Tm) -> [Tm; 4] {
        let ks = self.keys(c, x, d);
        from_fn(|i| self.keys[i].has(ks[i]))
    }
}

fn evidence(d: &crate::band_claims::Demand, name: &str) -> DHashMap<u128, u32> {
    let mut map = DHashMap::default();
    if let Some(s) = d.entries().get(name) {
        let rows = s.sorted();
        assert!(rows.w() <= 128 + RANK_W);
        for j in 0..rows.len() {
            let token = rows.word(j, 0) as u128 | ((rows.word(j, 1) as u128) << 64);
            let key = (token >> RANK_W) | ((rows.word(j, 2) as u128) << (128 - RANK_W));
            map.entry(key).or_insert((token as u32) % (1 << RANK_W));
        }
    }
    map
}

pub(super) fn profile(
    ir: &IR,
    w: I,
    d: &crate::band_claims::Demand,
    i: &crate::relational_rules::Instance,
) -> Profile {
    let rays = rays();
    let note = evidence(d, NOTE);
    let ray = evidence(d, RAY);

    let mut wins = vec![vec![]; ir.clauses.len()];
    for j in &ir.jobs {
        wins[j.c].push((j.k.pack(), j.rank));
    }

    let mut raw = 0;
    let mut uses = [0; 4];
    let mut keys = WIDTH.map(|r| Column::new(w + r));
    for (a, c) in ir.clauses.iter().enumerate() {
        let mut lists: [Vec<_>; 4] = Default::default();
        raw += c.outlets.len() * wins[a].len();
        for &(x, d) in &c.outlets {
            let port = |j: I| ((book().sp[c.sp][j].t << 10) | rays[x].q[j]) << 4 | d;
            let ok = |end: Option<I>| {
                wins[a].iter().all(|&(k, rank)| {
                    let idx = index_of(k, small(c.y), small(x), small(d), end);
                    let m = if end.is_none() { &ray } else { &note };
                    m.get(&idx).is_some_and(|&r| r <= rank)
                })
            };
            if ok(Some(0)) {
                lists[0].push(port(0));
            } else if ok(Some(1)) {
                lists[1].push(port(1));
            } else if ok(None) {
                lists[2].push(x);
            } else {
                lists[3].push(x << 4 | d);
            }
        }
        for j in 0..4 {
            unique(&mut lists[j]);
            uses[j] += wins[a].len() * lists[j].len();
            for &x in &lists[j] {
                keys[j].push(&Bv::new(w + WIDTH[j], (a << WIDTH[j]) | x));
            }
        }
    }
    eprintln!("Convoy obligations raw {raw}, profile {uses:?}");
    Profile { keys: keys.map(Table::lit), q: i.scalars["Raw.q"].body }
}
