//! Propagate root pair losses across a three-ray star (solver based on
//! pilot root12). Events log projected triples rather than individual
//! ray pairs; see Band.Star for the logic.

use super::{super::*, BANS};

pub(super) type Logs = Vec<(Stamp, Vec<u64>)>;

const KEY_W: I = 44;
const PLAY_W: I = 19;

/// Key: sp, side, projected arm of x, angular gap, arm of y.
fn key(id: I, r: I, x: Ray, d: I, y: Ray) -> u64 {
    let t = book().sp[id][r].t;
    let arm = |a: Ray| (a.q[r] | t << 10 | a.gap(r) << 12) as u64;
    (id | r << 7) as u64 | arm(x) << 8 | (d as u64) << 24 | arm(y) << 28
}

struct Proj {
    // endpoint local (angle gap from pivot, pipe)  ->  key
    dict: Vec<I>,
    reps: Vec<I>,
    // ray  ->  key
    ray: Vec<I>,
    // support by directed gap
    ok: Vec<Vec<u16>>,
}

fn proj(l: &LaneX, r: I) -> Proj {
    let mut dict = vec![0; 12 * ty(l.sp()[r].t).p.len()];
    let mut reps = vec![0];
    let ray: Vec<_> = l
        .rays
        .iter()
        .enumerate()
        .map(|(i, x)| {
            let a = &mut dict[x.q[r] * 12 + x.gap(r)];
            if *a == 0 {
                *a = reps.len();
                reps.push(i);
            }
            *a
        })
        .collect();
    let m = reps.len();
    let mut ok = vec![vec![0; m]; m];
    let mut rows = vec![Block::default(); m];
    for (j, batch) in l.rel.as_ref().unwrap().batch.iter().enumerate() {
        rows.fill(Block::default());
        for (a, &z) in batch.iter().zip(&ray) {
            for k in 0..3 {
                rows[z][k] = rows[z][k] | a[k];
            }
        }
        for i in 1..m {
            let s = l.rays[reps[i]].slot();
            for k in 0..3 {
                for a in rows[i][k].iter() {
                    let y = j * B + a;
                    ok[i][ray[y]] |= 1 << gap(s, l.rays[y].slot(), k);
                }
            }
        }
    }
    Proj { dict, reps, ray, ok }
}

fn star(l: &mut LaneX, r: I, tab: &[[Proj; 2]], events: &mut Vec<u64>) {
    let here = &tab[l.id][r];
    let side = l.sp()[r];
    let t = side.t;
    let m = here.reps.len();
    let mut cut = vec![vec![0u8; m]; m];
    for i in 1..m {
        let y = l.rays[here.reps[i]];
        let p = pipe(t, y.q[r]);
        if !p.on() {
            continue;
        }
        let sp = book().sp[p.id];
        let (s, g) = (0..2)
            .find_map(|s| {
                if sp[s].t != t {
                    return None;
                }
                ty(t).sym.iter().find(|&&g| g.p(t, y.q[r]) == sp[s].p).map(|&g| (s, g))
            })
            .unwrap();
        let there = &tab[p.id][s];
        let pivot = there.dict[g.p(t, side.p) * 12 + g.gap(neg(y.gap(r)))];
        let row = &there.ok[pivot];
        for j in 1..m {
            let poss = here.ok[i][j];
            if poss == 0 {
                continue;
            }
            let z = l.rays[here.reps[j]];
            let off = g.p(t, z.q[r]) * 12;
            let bit = 1 << g.gap(z.gap(r));
            for k in 0..3 {
                let d = gap(y.slot(), z.slot(), k);
                if poss >> d & 1 != 0 && row[there.dict[off + g.gap(d)]] & bit == 0 {
                    cut[i][j] |= 1 << k;
                    let play = (p.id | s << 7 | g.0 << 8) as u64;
                    events.push(key(l.id, r, y, d, z) | play << KEY_W);
                }
            }
        }
    }
    let dirty: Vec<_> = cut.iter().map(|r| r.iter().any(|&x| x != 0)).collect();
    let rel = l.rel.as_mut().unwrap();
    for (j, batch) in rel.batch.iter_mut().enumerate() {
        let q = &here.ray[j * B..];
        for (a, &i) in batch.iter_mut().zip(&here.ray) {
            if !dirty[i] {
                continue;
            }
            for k in 0..3 {
                let old = a[k];
                for x in old.iter() {
                    if cut[i][q[x]] >> k & 1 != 0 {
                        a[k].del(x);
                    }
                }
            }
        }
    }
}

pub(super) fn solve(ls: &mut [LaneX], stamp: Stamp, logs: &mut Logs) {
    let tab = par(ls, || (), |_, _, l| from_fn(|r| proj(l, r)));
    let parts = par(
        ls,
        || (),
        |_, _, l| {
            let mut events = vec![];
            for r in 0..2 {
                star(l, r, &tab, &mut events);
            }
            l.rel.as_mut().unwrap().meet();
            events
        },
    );
    let mut out = Vec::with_capacity(parts.iter().map(Vec::len).sum());
    for xs in parts {
        out.extend(xs);
    }
    logs.push((stamp, out));
}

use crate::band_claims::{Claim, Pack};
use crate::relational_algebra::{Bv, Column, Table, Tm, bits as width};
use std::collections::HashMap;

const TRIPLE: &str = "E.Triple";
const BAN: &str = "E.TripleLoss";
const RWL: &str = "E.RWL";
const STAR: &str = "E.Root.Star";
const TOKEN_W: I = 40;

struct Buckets {
    data: HashMap<(I, I, I, I), Vec<(Stamp, I)>>,
}
fn srcids() -> &'static [I] {
    static IDS: OnceLock<Vec<I>> = OnceLock::new();
    IDS.get_or_init(|| {
        let mut ids = vec![];
        for (i, l) in source().rays().iter().enumerate() {
            ids.resize(ids.len() + l.len(), i);
        }
        ids
    })
}
impl Buckets {
    fn new(f: &EdgeData) -> Self {
        let deaths = rlist::death(f).data();
        let mut data = HashMap::<_, Vec<_>>::new();
        for (i, (&sp, x)) in srcids().iter().zip(rays()).enumerate() {
            for r in 0..2 {
                data.entry((sp, r, x.q[r], x.gap(r)))
                    .or_default()
                    .push((deaths.get(i).to_usize(), i));
            }
        }
        for v in data.values_mut() {
            v.sort_unstable();
        }
        Self { data }
    }

    fn get(&self, e: u64, rank: Stamp) -> (I, &[(Stamp, I)], I, &[(Stamp, I)]) {
        let k = e as I;
        let p = k >> KEY_W;
        let sp = p & 127;
        let r = p >> 7 & 1;
        let g = G(p >> 8);
        let side = book().sp[k & 127][k >> 7 & 1];
        let lookup = |q, a| {
            let b =
                self.data.get(&(sp, r, g.p(side.t, q), g.gap(a))).map_or(&[][..], |v| v.as_slice());
            &b[b.partition_point(|&(t, _)| t <= rank)..]
        };

        (
            sp,
            lookup(side.p, neg(k >> 20 & 15)),
            g.gap(k >> 40 & 15),
            lookup(k >> 28 & 1023, k >> 24 & 15),
        )
    }
}

/// Rows concatenated from the step logs, compacted in order.
fn rows(p: &Pack, f: &EdgeData) -> Vec<(u64, Stamp)> {
    let logs = &f.root.star;
    let n = logs.iter().map(|(_, xs)| xs.len()).sum();
    if let Some(d) = p.prev() {
        let mut logs = &logs[..];
        let mut base = 0;
        d.sorted(BAN, width(n))
            .iter()
            .map(|x| {
                let i = x.to_usize();
                while i - base >= logs[0].1.len() {
                    base += logs[0].1.len();
                    logs = &logs[1..];
                }
                (logs[0].1[i - base], logs[0].0)
            })
            .collect()
    } else {
        let mut rows = Vec::with_capacity(n);
        for &(rank, ref xs) in logs {
            rows.extend(xs.iter().map(|&x| (x, rank)));
        }
        rows
    }
}

pub(super) fn register(p: &mut Pack, f: &EdgeData, _i: &crate::relational_rules::Instance) {
    let rows = rows(p, f);
    let n = rows.len();
    let ix_w = width(n);
    let ix = Tm::var(ix_w, 1);
    let event =
        Table::lit(Column::from_fn(KEY_W + PLAY_W, n, |i| Bv::new(KEY_W + PLAY_W, rows[i].0 as I)))
            .row(ix);
    let play = event.extract(KEY_W, PLAY_W);

    p.add(
        BAN,
        Claim {
            pred: TRIPLE.into(),
            ix_w,
            rank: Table::lit(Column::from_fn(RANK_W, n, |i| Bv::new(RANK_W, rows[i].1))).row(ix),
            priority: 98,
            valid: ix.below(n),
            guard: p.schema().key(TRIPLE).eqb(event.resize(KEY_W)),
            effect: Tm::bool(false),
        },
        move |s| {
            let target = s.call(s.root(), "E.TripleReroot", play).atoms[0];
            let lift = s.call(target, "E.TripleLift", Tm::zero(0));
            let pair = lift.atoms[0];
            s.scan(ix);
            for i in lift.guarded {
                s.activate(i);
            }
            for a in s.project(pair, "E.pair_facts") {
                let i = s.cite(a, RWL, s.rank().app(play.resize(7)));
                s.activate(i);
            }
            s.call(pair, "E.pair_port", play.extract(7, 1).not());
            s.invoke_at(pair, "E.RootBan");
        },
    );

    p.certify_with_dynamic(BAN, proof);

    let buckets = Buckets::new(f);
    // Choose a present matching triple; prefer earlier and cheaper.
    let mut map = HashMap::with_capacity(rows.len());
    for (i, &(e, rank)) in rows.iter().enumerate() {
        let (_, xs, _, ys) = buckets.get(e, rank);
        map.entry(e & ((1 << KEY_W) - 1)).or_insert((rank, xs.len() * ys.len(), i));
    }
    let choose = move |pair: I| {
        let x = pair & ((1 << 18) - 1);
        let (sp, x, d, y) = (srcids()[x], rays()[x], pair >> 18 & 15, rays()[pair >> 22]);
        (0..4)
            .filter_map(|label| {
                let r = label % 2;
                let k = if label < 2 { key(sp, r, x, d, y) } else { key(sp, r, y, neg(d), x) };
                map.get(&k).map(|t| (*t, label))
            })
            .min()
    };
    if let Some(d) = p.prev() {
        let mut col = Column::new(ix_w + 2);
        for pair in d.sorted(STAR, TOKEN_W).iter() {
            let ((_, _, i), label) = choose(pair.to_usize()).unwrap_or_default();
            col.push(&Bv::new(ix_w + 2, label + 4 * i));
        }
        let labels = Table::lit(col);
        p.on_group("E.Pair", "E.RootStarProof", move |s, a| {
            let t = labels.row(s.ix());
            let triple = s.call(a, "E.TripleProject", t.resize(2)).atoms[0];
            s.cite(triple, BAN, t.extract(2, ix_w));
            s.scan(s.ix());
        });
    } else {
        p.custom(STAR, move |_, bid, xs| {
            let mut out = Column::new(ix_w);
            for v in xs.iter() {
                let ((t, _, i), _) = choose(v.to_usize()).unwrap();
                assert!(t <= bid.rank.to_usize());
                out.push(&Bv::new(ix_w, i));
            }
            vec![(BAN.into(), out)]
        });
        p.custom(BAN, move |_, bid, ts| {
            let rank = bid.rank.to_usize();
            let mut seen = [false; 128];
            let mut wl = Column::new(RANK_W + 7);
            let mut pairs = Column::new(TOKEN_W);
            for t in ts.iter() {
                let event = rows[t.to_usize()].0;
                let (sp, xs, d, ys) = buckets.get(event, rank);
                let r = 1 - (event as I >> (KEY_W + 7) & 1);
                let atlas = &source().pair[book().sp[sp][r].t];
                if !seen[sp] {
                    seen[sp] = true;
                    wl.push(&Bv::new(RANK_W + 7, sp + 128 * rank));
                }
                for &(_, x) in xs {
                    for &(_, y) in ys {
                        if (d != 0 || x == y) && atlas[rays()[x].q[r]][d].get(rays()[y].q[r]) {
                            pairs.push(&Bv::new(TOKEN_W, x | d << 18 | y << 22));
                        }
                    }
                }
            }
            let mut out = vec![(RWL.into(), wl)];
            for name in BANS {
                out.push((name.into(), pairs.clone()));
            }
            out
        });
    }
}

/// Prove Triple losses. The two arm joins are forced by guarded lift
/// facts; the inequalities in the joins by RWL (positive whitelist for
/// Sym). Filter cheaply by the other side's static pair table (and the
/// gap-zero check); everything left needs a previous root pair loss.
///
/// Retrogrades scripted in register() follow this plan. Root.Star is
/// proved by projecting one side, demand-the-triple row providing direct
/// citation (label and row index tables constructed after compaction).
fn proof(
    b: &crate::band_claims::Builder,
) -> (crate::relational_algebra::Thm, crate::joins::Choices) {
    let q = b.query();
    let target = b.calls()[0].atoms[0];
    let lift = &b.calls()[1];
    let arm_prefix = target.key().resize(8);
    let side = target.key().extract(7, 1);
    let zero = q.rules[b.calls()[2].guarded[1]].hyp();
    let static_pair = q.rules[b.calls()[3].guarded[0]].hyp();
    let wl: Vec<_> = b
        .origins()
        .iter()
        .enumerate()
        .filter(|(_, o)| matches!(o, crate::band_claims::Origin::Claim(_, n, _) if n==RWL))
        .map(|(i, _)| q.rules[i])
        .collect();
    let dyns = q.cfg.dynamic.keys().copied().collect::<Vec<_>>();

    crate::joins::factor::prove_dynamic(q, |e| {
        e.focus(&q.pos);
        let mut r = e.scan(b.ix())?;
        // Rerouting and whitelist guards hold by inspection on the losses.
        e.learn(&r, target.guard())?;
        for w in &wl {
            e.learn(&r, w.guard)?;
        }
        for &i in &lift.guarded {
            e.record(q.rules[i].effect)?;
        }
        for w in &wl {
            e.record(w.effect)?;
        }

        // Join each arm with possible lifts to a ray, up to expiration.
        let sides = e.scan(side)?;
        for (i, w) in wl.iter().enumerate() {
            let keys = [arm_prefix, target.key().extract(8 + 20 * i, 16)];
            let rays = e.scan(lift.witness.extract(i * 18, 18))?;
            let candidates = e.join(&sides, &rays, &[])?;
            let crate::relational_algebra::Node::Ult(rank, death) = w.effect.node() else {
                panic!()
            };
            r = e.join_range(&r, &candidates, &keys, rank, death)?;
        }

        r = e.filter(&r, &[zero, static_pair])?;
        e.filter_dynamic(&r, &dyns)?;
        Ok(())
    })
}
