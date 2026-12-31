//! Backward trace.
//!
//! Group requests by Site and by base (partial beam). AC need not
//! run at all on most requests, even at AC sites.
//!
//! A trace records the AC steps needed and lists of prior losses on
//! edges and at nodes to use. All demands are logical (for keys);
//! the proof may reorganize the data, change routes or skip losses.
//!
//! Determinism: we can regenerate with all the demands at one site
//! grouped together. This is also how scheduler calls arrive in an
//! ordinary BackwardPass run (all external users have strictly higher rank).

use super::*;
use crate::band_claims::Pack;

pub(super) type Base = [Option<I>; 4];
type Vote = (I, I);

/// An individual AC step in a beam. Passes suffice as ranks for
/// dependencies.
pub(super) struct Step {
    pub x: I,
    pub why: Why,
}

use arc_consistency::Loss as Why;

pub(super) struct Response {
    /// Prove Has negative, covering Has and any omitted Vote requests
    pub has: Option<Need>,
    /// Individual requested Vote negatives
    votes: Vec<Vote>,
    /// Only possibly nonempty at full base and AC site. Reverse order.
    pub steps: Vec<Step>,
}

pub(super) struct Trace {
    pub bases: BTreeMap<Base, Response>,
    /// (lane, kind, row) → set of rays to block there
    pub edges: BTreeMap<(I, I, I), Bits>,
    /// N.Pair keys
    pub pairs: Vec<u64>,
    /// E.Pair root deficits to use
    pub pin: Vec<pins::Bad>,
}

// Summary line, aggregated in retro.
// 0 sites; 1 raw shots; 2 bases; 3 lost beams (prove Has, all base widths);
// 4 votes; 5 AC runs; 6 AC need steps; 7 AC exit steps; 8 unused;
// 9 target shots on has; 10 shots on vote;
// 11 shots on AC need; 12 shots on AC exit;
// 13 prior edge demands; 14 prior pair demands (phase-local)
pub(super) type Count = [u64; 15];

mod edges;
mod index;
mod pairs;
mod replay;

pub(super) fn trace(t: Site, g: &Grid, qs: &[Query]) -> (Trace, Count) {
    let mut play = replay::Play::new(g);
    let bases = qs
        .chunk_by(|a, b| a.base == b.base)
        .map(|qs| (qs[0].base, play.base(t.job.full, t.phase.ac, qs)))
        .collect();
    let (edges, pin) = play.edges.finish(g);
    let pairs = play.pairs.finish();
    (Trace { bases, edges, pairs, pin }, play.count)
}

pub(super) fn group(ts: &[Site], xs: &Column) -> Vec<(I, Vec<Query>)> {
    let mut m: BTreeMap<I, Vec<Query>> = BTreeMap::new();
    for (id, q) in xs.iter().map(Query::decode) {
        m.entry(id).or_default().push(q);
    }
    let mut out: Vec<_> = m.into_iter().collect();
    for (_, qs) in &mut out {
        unique(qs);
    }
    out.sort_by_key(|(i, qs)| std::cmp::Reverse((ts[*i].job.full, qs.len())));
    out
}

/// All sites here in one phase.
fn demands(ts: &[Site], mut work: Vec<(I, Vec<Query>)>) -> Vec<(String, Column)> {
    let snap = &ts[work[0].0].phase.snap;
    let raw = Column::from_fn(JOB, work.len(), |i| bv(JOB, work[i].0));
    let out = par(
        &mut work,
        || (),
        |_, _, (id, qs)| {
            let t = ts[*id];
            assert_eq!(t.phase.snap.open, snap.open);
            let (trace, count) = trace(t, &t.grid(), qs);
            (trace.edges, trace.pairs, trace.pin, count)
        },
    );

    let rank = bv(RANK_W, snap.open + 1);
    let mut c: Count = [0; 15];
    let mut edges = BTreeMap::new();
    let mut pairs = vec![];
    let mut pins = vec![];
    for (es, p, pin, count) in out {
        pins.extend(pin);
        for (k, ys) in es {
            edges.entry(k).and_modify(|b: &mut Bits| b.or(&ys)).or_insert(ys);
        }
        pairs.extend(p);
        for (x, y) in c.iter_mut().zip(count) {
            *x += y;
        }
    }

    let es = edges::tokens(edges, snap, &rank);
    unique(&mut pairs);
    let ps = Column::from_fn(RANK_W + 52, pairs.len(), |i| bv(52, pairs[i] as I).app(&rank));
    c[13] = es.len() as u64;
    c[14] = ps.len() as u64;
    let pins = edges::pin_tokens(pins, snap, &rank);
    eprintln!("tube inner open={} {:?} pin={}", snap.open, c, pins.len());
    let mut demand =
        vec![("E.MemoSym".into(), es), ("N.MemoPair".into(), ps), ("T.Raw".into(), raw)];
    if pins.len() != 0 {
        demand.push(("E.RootMemo".into(), pins));
    }
    demand
}

pub(super) fn retro<'a>(f: &'a TubeData, p: &mut Pack<'a>) {
    let ts = f.jobs();
    p.custom(BAN, move |p, _, xs| {
        let mut out = demands(&ts, group(&ts, xs));
        // For partial testing when a module is not wired
        out.retain(|(k, _)| {
            if p.problem().claims.contains_key(k) {
                true
            } else {
                eprintln!("tube: omitted {k}");
                false
            }
        });
        out
    });
}
