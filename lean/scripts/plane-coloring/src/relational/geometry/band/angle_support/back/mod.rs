//! Retrograde and proof generation for angular jobs.
//!
//! The sweep routines don't need to be formally verified, nor do we need
//! serialize their full state as a proof object. Instead we ask for
//! refutations of particular predicates (e.g. one pair at a context).
//! Reasons come from replaying the solver locally and finding failed
//! challenges. A retrograde recursively requests the data we'll need,
//! before generating a compact proof.

use super::*;
use crate::relational_algebra::{Bv, Column};
use std::rc::Rc;

mod geometry;
mod history;
mod reverse;

use geometry::*;
use history::*;

// Local indices in a replayed job (not globally meaningful).

/// Local symbol index.
type X = usize;
/// Endpoint.
type Ep = usize;
/// Gap from e.g. anchor.
type Gap = usize;
/// Column.
type Col = Option<X>;

/// Beat at endpoint. Representative tune, zone at slot zero.
/// If multiple rotations consistent with catalog representative, we
/// still just use the solver's beat records at that zone.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
struct Beat {
    i: Ep,
    id: u32,
    z: Z,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
struct Pair(X, Gap, X);

impl Pair {
    fn diag(x: X) -> Self {
        Pair(x, 0, x)
    }
    fn swap(self) -> Self {
        Pair(self.2, neg(self.1), self.0)
    }
}

/// Note data at an endpoint.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
struct Note {
    p: u16,
    z: Z,
    d: Gap,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
enum Pred {
    Has,
    Sym,
    Pair,
    Beat,
    PortPair,
    PortBeat,
    Note,
    SReach,
    PReach,
    JReach,
}

impl Pred {
    const TARGET: [Self; 4] = [Self::Has, Self::Sym, Self::Pair, Self::Beat];
    const PRIOR: [Self; 4] = [Self::Sym, Self::Pair, Self::PortPair, Self::PortBeat];

    fn name(self, prefix: &str) -> String {
        match self {
            Self::PortPair => "N.Pair".into(),
            Self::PortBeat => "N.Beat".into(),
            _ => format!("{prefix}.{self:?}"),
        }
    }
}

/// Negative claim reasons. Payload indicated. Job index accompanies
/// reasons with symbol-whitelist dependencies.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
enum Why {
    Prior(Pred),
    HasMark, // demand
    SymEmpty,
    SymDiag,
    SymReach, // direction failed
    SymNote,  // endpoint
    SymMark,  // demand
    PairSym,
    PairReach, // direction failed
    PairNote,  // endpoint
    PairSwap,
    BeatRot, // ambient slot
    BeatEmpty,
    BeatPort,
    BeatPin,  // Note or reach blocker at representative in pin column
    BeatSeed, // ambient slot lacking seed
    BeatEdge, // ambient i,j for missing slot pair in node
    BeatMark, // demand
    NoteSymbols,
    NoteArcs,
    SReach,
    PReach,
    PairJL,
    PairJR,
    JReach,
}

impl Why {
    fn pred(self) -> Pred {
        use self::Why::*;
        match self {
            Prior(p) => p,
            HasMark => Pred::Has,
            SymEmpty | SymDiag | SymReach | SymNote | SymMark => Pred::Sym,
            PairSym | PairReach | PairNote | PairSwap => Pred::Pair,
            BeatRot | BeatEmpty | BeatPort | BeatPin | BeatSeed | BeatEdge | BeatMark => Pred::Beat,
            NoteSymbols | NoteArcs => Pred::Note,
            SReach => Pred::SReach,
            PReach => Pred::PReach,
            PairJL | PairJR => Pred::Pair,
            JReach => Pred::JReach,
        }
    }

    fn uses_job(self) -> bool {
        use self::Why::*;
        matches!(self, HasMark | SymMark | BeatSeed | BeatMark | NoteSymbols | SReach)
    }
}

// Output. At batch end, full extraction sends external demands; compact
// accumulates internal claim rows (encoded keys) by reason.

#[derive(Default)]
struct Logs<T = Vec<boundary::Task>> {
    /// Only keep Prior rows (enough for the full retrograde).
    skip: bool,
    rows: BTreeMap<Why, Log>,
    tasks: T,
    counts: BTreeMap<Why, usize>,
    rwl: Vec<u32>,
    root: Vec<usize>,
}

struct Log {
    key: Column,
    rank: Vec<u32>,
    payload: Column,
}

impl Log {
    fn new(key: usize, payload: usize) -> Self {
        Self { key: Column::new(key), rank: vec![], payload: Column::new(payload) }
    }
}

struct Output<'a> {
    sink: &'a mut Logs,
    job: u32,
    selectors: std::collections::BTreeSet<boundary::Sel<Bv>>,
}

fn jobval(job: u32) -> Bv {
    Bv::new(32, job as usize)
}

impl Output<'_> {
    fn add(&mut self, key: Bv, rank: Stamp, why: Why, payload: Bv) {
        *self.sink.counts.entry(why).or_default() += 1;
        if self.sink.skip && !matches!(why, Why::Prior(_)) {
            return;
        }
        let payload = if why.uses_job() { payload.app(&jobval(self.job)) } else { payload };
        let log = self.sink.rows.entry(why).or_insert_with(|| Log::new(key.w(), payload.w()));
        log.key.push(&key);
        log.rank.push(u32::try_from(rank).unwrap());
        log.payload.push(&payload);
    }

    fn simple(&mut self, key: Bv, rank: Stamp, why: Why) {
        self.add(key, rank, why, Bv::zero(0))
    }

    fn prior(&mut self, key: Bv, base: Stamp, pred: Pred) {
        self.simple(key, base, Why::Prior(pred))
    }

    fn select(&mut self, s: boundary::Sel<Bv>) {
        self.selectors.insert(s);
    }
}

struct Site<'a> {
    e: End<'a>,
    port: Option<(Bv, &'a Dyads)>,
}

impl Site<'_> {
    fn cat(&self) -> &'static Ways {
        super::super::catalog().ways(self.e.t)
    }

    /// Apply relative reflection to a slot index 0–5.
    fn step(&self, j: usize) -> usize {
        if self.e.rev { (6 - j) % 6 } else { j }
    }

    fn q(&self, p: u16) -> Bv {
        qval(self.e.t, p)
    }

    fn tune(&self, id: u32) -> Tune {
        self.cat().recs[id as usize].tune
    }

    fn encode(&self, id: u32) -> Bv {
        Bv::pack(&self.tune(id).map(|p| self.q(p)))
    }
}

struct Local<'a> {
    archive: &'a dyn Archive,
    death: Option<&'a [Stamp]>,
    geo: Geo,
    z: Vec<Z>,
    ends: Vec<Site<'a>>,
    obl: marks::Oblig,

    key: Bv,
    symbol: Vec<Bv>,
    symbol_w: usize,
    /// Demand code of each solver-used mark.
    mark: Vec<Option<Bv>>,
    order: Vec<usize>,

    /// Bottom stamp of reserved range. No rows at top two stamps.
    base: Stamp,
    top: Stamp,
}

fn gapval(d: Gap) -> Bv {
    Bv::new(4, d)
}
fn qval(t: usize, p: u16) -> Bv {
    Bv::new(12, t * 1024 + p as usize)
}
fn slot(j: usize) -> Bv {
    Bv::new(3, j)
}
fn ep(i: Ep) -> Bv {
    Bv::new(2, i)
}

impl Local<'_> {
    fn node(&self) -> bool {
        self.geo.node()
    }

    fn mark(&self, m: usize) -> Bv {
        self.mark[m].clone().unwrap()
    }

    fn count(&self) -> usize {
        self.symbol.len()
    }

    fn valid(&self, Pair(x, d, y): Pair) -> bool {
        (d != 0 || x == y) && self.geo.ok(self.z[x], d, self.z[y])
    }

    fn symkey(&self, x: X) -> Bv {
        self.symbol[x].app(&self.key)
    }
    fn pairkey(&self, Pair(x, d, y): Pair) -> Bv {
        self.symbol[y].app(&gapval(d)).app(&self.symkey(x))
    }
    fn beatkey(&self, Beat { i, id, z }: Beat) -> Bv {
        Bv::pack(&[self.key.clone(), ep(i), self.ends[i].encode(id), self.geo.encode(z)])
    }
    fn colkey(&self, col: Col) -> Bv {
        let x = col.map_or_else(|| Bv::zero(self.symbol_w), |x| self.symbol[x].clone());
        x.app(&Bv::bool(col.is_some())).app(&self.key)
    }
    fn notekey(&self, i: Ep, col: Col, n: Note) -> Bv {
        Bv::pack(&[self.colkey(col), ep(i), self.ends[i].q(n.p), self.geo.encode(n.z), gapval(n.d)])
    }
    fn portbeat(&self, i: Ep, id: u32) -> Bv {
        let end = &self.ends[i];
        let k = end.port.as_ref().unwrap().0.clone();
        Bv::pack(&[k, ep(0), end.encode(id), Bv::zero(8)])
    }
    fn portpair(&self, i: Ep, p: u16, d: Gap, q: u16) -> Bv {
        let end = &self.ends[i];
        let k = end.port.as_ref().unwrap().0.clone();
        Bv::pack(&[k, end.q(p), gapval(d), end.q(q)])
    }

    fn project(&self, i: Ep, x: X, d: Gap) -> Note {
        Note { p: short(self.ends[i].e.p[x]), z: self.z[x], d }
    }
}
use history::Stage;

mod match_mark;
mod replay;

use crate::band_claims::{Atom, Claim, Pack, Session};
use crate::relational_algebra::Tm;
use crate::relational_rules::Instance;
mod compact;
mod full;
pub use compact::{adj_base, adjacency};

/// Interface of archive.rs. `prefix` is the namespace of the predicates
/// in the Claim schema; jobs of one prefix all have the same setup.
pub(super) fn register<'a>(
    pack: &mut Pack<'a>,
    instance: &'a Instance,
    prefix: &str,
    archive: Box<dyn Archive + 'a>,
) {
    // Require angular rules (also in full; common schemas preferable for
    // testing). Width of demand = others + mark.
    let demand = pack.schema().rule(&format!("{prefix}.has_demand")).play_w;
    let layout = replay::Layout {
        death: archive.death().map(|t| (t, t.data().iter().map(|v| v.to_usize()).collect())),
        node: prefix == "N",
        matcher: (prefix == "E").then(|| match_mark::Matcher::new(instance)),
        symbol: pack.schema().w(&Pred::Sym.name(prefix)) - pack.schema().w(&Pred::Has.name(prefix)),
        mark: demand - 24,
    };

    if pack.prev().is_none() {
        full::register(pack, instance, prefix, layout, archive);
    } else {
        compact::register(pack, instance, prefix, &layout, archive.as_ref());
    }
}

fn target(prefix: &str, p: Pred) -> String {
    format!("ang/{prefix}/target/{p:?}")
}
const BAN_GROUP: &str = "ang/target";

pub(super) fn ban(s: &mut Session, a: Atom, prefix: &str, job: Tm) {
    assert_eq!(job.w(), 32);
    let p = Pred::TARGET.into_iter().find(|&p| p.name(prefix) == s.pred(a)).unwrap();
    if s.pack().prev().is_none() {
        s.cite(a, &target(prefix, p), a.key().app(job));
    } else {
        // Directly use our (earliest) proved ban on this key. Compact logs
        // needn't remember which job stamps were used for citations.
        s.invoke_at(a, BAN_GROUP);
    }
}
