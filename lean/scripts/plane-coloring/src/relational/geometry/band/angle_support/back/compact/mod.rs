//! Compact reconstruction and proof-claim packaging.
//!
//! With a slice from retrograde mode we only need actual target exclusions,
//! not the whole solver's negatives. Rerun backward on the demanded targets,
//! collecting reasons. Each exclusion is proved separately using its local
//! reason and lower claims; no need prove solver invariants or validate
//! snapshots. Queries in proofs need to check, e.g., that genuinely all
//! alternatives were accounted for, regardless of how the retrograde code
//! was written.

use super::*;
use crate::band_claims::ledger::Segment;
use crate::relational_algebra::{Table, bits};

mod prove;
mod shapes;

mod cut;
pub(super) mod joint;
pub use self::joint::{adj_base, adjacency};

fn collect(pack: &Pack, prefix: &str, layout: &replay::Layout, archive: &dyn Archive) -> Logs {
    let start = std::time::Instant::now();
    let prev = pack.prev().unwrap();
    let mut stamps: BTreeMap<Stamp, replay::Batch> = BTreeMap::new();

    for p in Pred::TARGET {
        let w = pack.schema().w(&p.name(prefix));
        let d = prev.sorted(&target(prefix, p), 32 + w);
        for x in d.iter() {
            let job = x.resize(32).to_usize() as u32;
            stamps
                .entry(archive.stamp(job))
                .or_default()
                .entry(job)
                .or_default()
                .push(p, x.extract(32, w));
        }
    }

    let jobs = stamps.values().map(|b| b.len()).sum::<usize>();
    eprintln!("compact angular {prefix} replay of {jobs} jobs");
    let mut sink = Logs::default();
    for (_, tasks) in stamps {
        replay::batch(archive, layout, tasks, &mut sink);
    }
    eprintln!("... {:.2}s, raw counts {:?}", start.elapsed().as_secs_f64(), sink.counts);
    sink
}

/// All exclusions on a predicate in one claim. Rows from each reason
/// occupy a segment. The lookup term (to pick a row from key) isn't required
/// correct; it's just used when producing proof citations.
struct Group {
    pred_name: String,
    key: Table,
    rank: Table,
    parts: Vec<Part>,
    main: String,
    lookup: Tm,
}

struct Part {
    why: Why,
    seg: Segment,
    payload: Table,
}

impl Group {
    /// Collapse logs on the same predicate. Keep earliest reason per key.
    /// This allows lookup independent of job and of any particular sweep run,
    /// assuming the compact replay covered the reasons needed.
    fn new(pack: &Pack, prefix: &str, p: Pred, rows: Vec<(Why, Log)>) -> Self {
        let pred_name = p.name(prefix);
        let key_term = pack.schema().key(&pred_name);
        let raw = rows.iter().map(|(_, l)| l.key.len()).sum();

        let mut keys = Column::with_capacity(key_term.w(), raw);
        let mut ranks = Vec::with_capacity(raw);
        let mut parts = vec![];
        for (why, l) in rows {
            let off = keys.len();
            keys.append(&l.key);
            ranks.extend(l.rank);
            parts.push((off, why, l.payload));
        }
        let perm = keys.argsort();
        let mut local = vec![Vec::<usize>::new(); parts.len()];
        let mut addr = vec![];
        for chunk in perm.chunk_by(|&i, &j| keys.cmp_at(i, j).is_eq()) {
            let i = *chunk.iter().min_by_key(|&&i| (ranks[i], i)).unwrap();
            let part = parts.partition_point(|(off, ..)| *off <= i) - 1;
            addr.push((part, local[part].len()));
            local[part].push(i - parts[part].0);
        }
        drop(perm);
        let n = addr.len();
        let path = format!("ang/{prefix}/{p:?}");
        let mut starts = vec![];
        let mut winners = vec![];
        let mut segments = vec![];

        for ((off, why, payload), ids) in parts.into_iter().zip(local) {
            starts.push(winners.len());
            if ids.is_empty() {
                continue;
            }
            let sub = match why {
                Why::Prior(_) => "Prior".into(),
                _ => format!("{why:?}"),
            };
            let name = format!("{path}/{sub}");
            eprintln!("{name} {} exclusions", ids.len());
            segments.push(Part {
                why,
                seg: Segment { name, off: winners.len(), len: ids.len() },
                payload: Table::lit(payload.select(&ids)),
            });
            winners.extend(ids.into_iter().map(|i| i + off));
        }
        let key = Table::lit(keys.select(&winners));
        drop(keys);
        let rank = Table::lit(Column::from_fn(pack.rank_w(), n, |i| {
            Bv::new(pack.rank_w(), ranks[winners[i]] as usize)
        }));

        // If only one reason, no extra aggregate claim. In particular, for
        // reachability we cite the (one) claim directly to allow μ descent.
        let (main, lookup) = if segments.len() == 1 {
            (segments[0].seg.name.clone(), key.rank(key_term))
        } else {
            let perm = Table::lit(Column::from_fn(bits(n), n, |i| {
                let (part, j) = addr[i];
                Bv::new(bits(n), starts[part] + j)
            }));
            let sorted = Table::map(n, key.row(perm.row(Tm::index(n))));
            (path, perm.row(sorted.rank(key_term)))
        };

        Group { pred_name, key, rank, parts: segments, main, lookup }
    }

    fn claim(&self, pack: &Pack, seg: Option<&Segment>) -> Claim {
        let key = pack.schema().key(&self.pred_name);
        let n = self.key.n();
        let len = seg.map_or(n, |s| s.len);
        let ix = Tm::var(bits(len), 1);
        let row = seg.map_or(ix, |s| s.global(n, ix));
        Claim {
            pred: self.pred_name.clone(),
            ix_w: ix.w(),
            rank: self.rank.row(row),
            priority: if seg.is_some() { 0 } else { 1 },
            valid: ix.below(len),
            guard: key.eqb(self.key.row(row)),
            effect: Tm::bool(false),
        }
    }

    fn cite(&self, s: &mut Session, a: Atom) {
        assert_eq!(self.pred_name, s.pred(a));
        s.cite_dynamic(a, &self.main, self.lookup);
    }
}

mod mask;

struct Context<'a> {
    mask: Option<mask::Mask>,
    death: Option<Table>,
    shapes: Option<shapes::Shapes>,
    instance: &'a Instance,
    prefix: String,
    key_w: usize, // context key width
    symbol_w: usize,
    boundary: boundary::Handle,
    groups: BTreeMap<Pred, Group>,
    cuts: Option<cut::Cuts>,
}

impl Context<'_> {
    fn mask(&self) -> mask::Mask {
        self.mask.unwrap()
    }

    fn node(&self) -> bool {
        self.prefix == "N"
    }
    fn name(&self, rule: &str) -> String {
        format!("{}.{rule}", self.prefix)
    }

    fn cite(&self, s: &mut Session, a: Atom, p: Pred) {
        if self.prefix == "E" && p == Pred::Sym {
            self.mask().dynamic(s, a);
        }
        if let Some(g) = self.groups.get(&p) {
            g.cite(s, a);
        }
        if self.prefix == "E" && p == Pred::Pair {
            s.invoke_at(a, "E.RootBan");
            self.port_blocks(s, a);
        }
    }

    /// One or both projections may directly account for a missing
    /// input pair. These include the static incompatibility checks.
    fn port_blocks(&self, s: &mut Session, a: Atom) {
        for r in [false, true] {
            let p = s.call(a, "E.pair_port", Tm::bool(r)).atoms[0];
            self.cite(s, p, Pred::PortPair);
        }
    }
}

pub(super) fn register<'a>(
    pack: &mut Pack<'a>,
    instance: &'a Instance,
    prefix: &str,
    layout: &replay::Layout,
    archive: &dyn Archive,
) {
    let mut sink = collect(pack, prefix, layout, archive);
    let mask = mask::take(pack, instance, prefix, &mut sink);
    let cuts = cut::take(prefix, &mut sink, pack);
    let joints = joint::take(&mut sink);
    let boundary = boundary::register(pack, instance, prefix, sink.tasks);
    let mut rows = BTreeMap::new();
    for (why, log) in sink.rows {
        rows.entry(why.pred()).or_insert_with(Vec::new).push((why, log));
    }

    let groups = rows.into_iter().map(|(p, v)| (p, Group::new(pack, prefix, p, v))).collect();
    let ctx = Rc::new(Context {
        mask,
        death: layout.death.as_ref().map(|v| v.0),
        instance,
        prefix: prefix.to_string(),
        key_w: pack.schema().w(&Pred::Has.name(prefix)),
        symbol_w: layout.symbol,
        boundary,
        cuts,
        shapes: shapes::register(pack, instance, &groups, layout),
        groups,
    });

    shapes::optimize(pack, &ctx);
    if let Some(c) = ctx.cuts {
        c.register(pack, ctx.clone());
    }
    for (&p, g) in &ctx.groups {
        for part in &g.parts {
            let ctx = ctx.clone();
            let why = part.why;
            let payload = part.payload;
            pack.add(&part.seg.name, g.claim(pack, Some(&part.seg)), move |s| {
                let data = payload.row(s.ix());
                prove::build(&ctx, s, why, data)
            });
        }
        if g.parts.len() > 1 {
            pack.aggregate(
                &g.main,
                g.key.n(),
                g.claim(pack, None),
                g.parts.iter().map(|p| p.seg.clone()).collect(),
            );
        }
        if Pred::TARGET.contains(&p) {
            let ctx = ctx.clone();
            pack.on_group(&g.pred_name, BAN_GROUP, move |s, a| ctx.groups[&p].cite(s, a));
        }
    }
    if prefix == "E" {
        let ctx = ctx.clone();
        pack.on_group("E.Pair", BAN_GROUP, move |s, a| ctx.port_blocks(s, a));
    }
    joint::finish(pack, archive, &ctx, joints);
}
mod serialize;
