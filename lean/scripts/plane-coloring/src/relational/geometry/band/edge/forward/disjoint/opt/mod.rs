//! Demand optimizer for both-vote interval certificates.
//!
//! Each batch of queries concerns a fixed lane, end, and both-vote stamp.
//! An *obstacle* says an address interval (subtree in canonical port space)
//! is banned under no condition (Any), or a label/ray condition. Two phases:
//!
//! * BackwardPass: find obstacles usable through the full negative ledgers. Pick
//!   relatively few covering all demanded pairs; request supporting memos.
//! * Compact: assemble bans from demanded obstacles. Coalesce intervals to
//!   cover each demand with few intervals. Share interval joins.
//!
//! Compact claims depend only on the resulting DAG. As usual these are for
//! generating the proofs, not verifying them; only the RA proofs are checked.

use super::*;
use crate::band_claims::{Claim, Demand, Pack};
use crate::relational_algebra::{Bv, Column, Table, Tm};
use interval::Ports;
use register::{CODE, ENDS, HAS, LINK, SYM, Y};
use std::{cell::OnceCell, cmp::Reverse, rc::Rc};

const BOTH: &str = root::BANS[2];
const ANY: &str = "E.NoPort";
const LABEL: &str = "N.MemoPair";
const RAY: &str = "E.MemoSym";

/// Synthetic retro-only tokens for carrying information to compact.
const QUERY: &str = "Both.Trace";
const TERM: &str = "Both.Leaf";
const W: I = 64;
const BUCKET: I = 13;

#[derive(Clone, Copy)]
struct End {
    side: Side,
    sp: I,
    r: I,
    ty: I,
    pivot: I,
    high: u32,
    atlas: &'static [Ray],
}

impl End {
    fn new(side: Side, ports: &Ports) -> Self {
        let sp = side as I / 2;
        let r = side as I % 2;
        let z = book().sp[sp][r];
        Self {
            side,
            sp,
            r,
            ty: z.t,
            pivot: z.p,
            high: small(ports.slots[ports.roots[z.t]].hi),
            atlas: rays(),
        }
    }
    fn label(self, x: u32) -> Sel {
        let y = self.atlas[x as I];
        Sel::Label(y.q[self.r] as u16, y.gap(self.r) as u8)
    }
}

impl Sel {
    fn code(self) -> I {
        match self {
            Sel::Any => 0,
            Sel::Label(q, d) => 1 + q as I * 16 + d as I,
            Sel::Ray(x) => (1 << Y) + x as I,
        }
    }
    fn decode(i: I) -> Sel {
        if i == 0 {
            Sel::Any
        } else if i < 1 << Y {
            Sel::Label(((i - 1) / 16) as u16, ((i - 1) % 16) as u8)
        } else {
            Sel::Ray(small(i - (1 << Y)))
        }
    }
}

type Query = [u32; 2]; // sorted

type Row = (Side, Sel);
type Clip = u32; // slot id

/// Full column format: bucket low (step number), side next, then payload
/// (query: x,y; leaf: slot, selector=19 bits).
#[derive(Clone, Copy)]
struct Key {
    step: I,
    side: Side,
}

impl Key {
    fn encode(self, data: I) -> Bv {
        Bv::new(W, self.step | (((self.side as I) | (data << 8)) << BUCKET))
    }
}

fn read(c: &Column) -> impl Iterator<Item = (Key, I)> + '_ {
    (0..c.len()).map(move |j| {
        let i = c.word(j, 0) as I;
        (Key { step: i & ((1 << BUCKET) - 1), side: (i >> BUCKET) as u8 }, i >> (BUCKET + 8))
    })
}

type Step = (Stamp, I, I); // stamp, epoch, r

mod packer;
mod raw;
mod regions;

pub(in super::super) fn install<'a>(p: &mut Pack<'a>, k: &'a BandData, f: &'a EdgeData) {
    let steps: Vec<_> = f.both_times().collect();
    assert!(steps.len() <= 1 << BUCKET);
    if let Some(d) = p.prev() {
        if d.len(QUERY) != 0 {
            let ports = Ports::new(&k.node);
            let dag = compact(d, &ports, &steps);
            planner::compact(p, &ports, dag);
        }
        return;
    }

    let times = Table::lit(Column::from_fn(RANK_W, steps.len(), |i| Bv::new(RANK_W, steps[i].0)));
    for name in [TERM, QUERY] {
        p.add(
            name,
            Claim {
                ix_w: W,
                rank: times.row(Tm::var(W, 1).resize(BUCKET)),
                priority: 60,
                valid: Tm::bool(true),
                ..Claim::goal("E.Pair", RANK_W)
            },
            |_| {},
        );
    }

    let cache = Rc::new(OnceCell::new());
    let init = move |p: &Pack| {
        let ports = Ports::new(&k.node);
        assert!(ports.slots.len() < 1 << 24);
        let obs = raw::Obstacles::new(&ports, p, &k.node);
        (ports, obs)
    };
    // Full tickets request projection memos.
    p.custom(QUERY, |_, _, _| vec![]);
    p.custom(TERM, {
        let cache = cache.clone();
        move |p, b, col| {
            let (ports, _) = cache.get_or_init(|| init(p));
            project(ports, &b.rank, col)
        }
    });

    // Replace empty Session proof in full (retro only).
    p.custom(BOTH, move |p, b, col| {
        let (ports, obs) = cache.get_or_init(|| init(p));
        let step = steps.binary_search_by_key(&b.rank.to_usize(), |q| q.0).unwrap();
        let (s, epoch, r) = steps[step];
        let mut by_sp = vec![vec![]; book().sp.len()];
        for v in col.iter() {
            let t = v.to_usize();
            let x = t & ((1 << Y) - 1);
            let y = t >> (Y + 4);
            by_sp[obs.spine(x)].push([small(x.min(y)), small(x.max(y))]);
        }
        let mut queries = Column::new(W);
        let mut terms = Column::new(W);
        for (sp, mut qs) in by_sp.into_iter().enumerate() {
            if qs.is_empty() {
                continue;
            }
            qs.sort_unstable();
            qs.dedup();

            let key = Key { step, side: (2 * sp + r) as Side };
            for &[x, y] in &qs {
                queries.push(&key.encode((x as I) | ((y as I) << Y)));
            }
            let end = End::new(key.side, ports);
            let events = obs.events(ports, end, small(s), epoch);
            for (sel, id) in regions::pick(ports, end, &qs, events) {
                terms.push(&key.encode((id as I) | (sel.code() << 24)));
            }
        }
        vec![(QUERY.into(), queries), (TERM.into(), terms)]
    });
}

fn terms(col: &Column) -> impl Iterator<Item = (Key, Sel, Clip)> + '_ {
    read(col).map(|(k, v)| (k, Sel::decode(v >> 24), small(v & ((1 << 24) - 1))))
}

fn project(ports: &Ports, stamp: &Bv, col: &Column) -> Vec<(String, Column)> {
    let ends: Vec<_> = (0..book().sp.len() * 2).map(|j| End::new(j as Side, ports)).collect();
    let mut has = Column::new(LINK + RANK_W);
    let mut label = Column::new(52 + RANK_W);
    let mut ray = Column::new(LINK + Y + RANK_W);
    for (key, sel, id) in terms(col) {
        let e = ends[key.side as I];
        let p = ports.slots[id as I].p;
        let link = || {
            let k = L::half(e.sp, e.r, p).pack();
            Bv::from_fn(LINK, |i| (k >> (64 * i)) as u64)
        };
        match sel {
            Sel::Any => has.push(&link().app(stamp)),
            Sel::Ray(x) => ray.push(&Bv::new(Y, x as I).app(&link()).app(stamp)),
            Sel::Label(q, d) => {
                let pipe = |x| p.g.p(e.ty, x) | (e.ty << 10);
                let dyad =
                    p.i | (pipe(e.pivot) << 24) | (p.g.gap(d as I) << 36) | (pipe(q as I) << 40);
                label.push(&Bv::new(52, dyad).app(stamp));
            }
        }
    }

    vec![(ANY.into(), has), (LABEL.into(), label), (RAY.into(), ray)]
}

fn compact(d: &Demand, ports: &Ports, steps: &[Step]) -> Dag {
    let mut qs = vec![];
    for (k, v) in read(&d.sorted(QUERY, W)) {
        qs.push(([small(v & ((1 << Y) - 1)), small(v >> Y)], k.step, k.side));
    }
    qs.sort_unstable();
    qs.dedup_by_key(|x| x.0);
    qs.sort_unstable_by_key(|x| (x.2, x.1, x.0));

    let mut clips: HashMap<Row, Vec<(I, Clip)>> = HashMap::new();
    for (k, sel, id) in terms(&d.sorted(TERM, W)) {
        clips.entry((k.side, sel)).or_default().push((k.step, id));
    }
    for v in clips.values_mut() {
        v.sort_unstable_by_key(|x| (x.1, x.0));
        v.dedup_by_key(|x| x.1);
    }

    let mut dag = Dag::default();
    for side in qs.chunk_by(|a, b| a.2 == b.2) {
        let end = End::new(side[0].2, ports);
        let mut pack = packer::DAG::new(ports, end, &mut dag);
        for g in side.chunk_by(|a, b| a.1 == b.1) {
            let step = g[0].1;
            let ps: Vec<Query> = g.iter().map(|x| x.0).collect();
            let events = |sel| {
                clips
                    .get(&(end.side, sel))
                    .into_iter()
                    .flatten()
                    .filter_map(|&(s, c)| (s <= step).then_some(c))
                    .collect()
            };
            regions::assemble(ports, end, &ps, events, &mut pack, small(steps[step].0));
        }
    }
    report(&dag);
    dag
}

fn report(d: &Dag) {
    let mut term = [0u32; 3];
    let mut join = [[0u32; 3]; 3];
    for x in &d.items {
        let [a, b] = x.sel.map(|s| match s {
            Sel::Any => 0,
            Sel::Label(..) => 1,
            Sel::Ray(_) => 2,
        });
        match x.how {
            How::Join(..) => join[a][b] += 1,
            How::Terminal(..) => term[a] += 1,
        }
    }
    eprintln!(
        "both DAG {} goals {} items (terms {term:?}, joins {join:?})",
        d.goals.len(),
        d.items.len()
    );
}
