//! Whitelist raw E ray candidates for each used mark shape.
//!
//! Challenge provides E.Sym(k,y), with y matching demand d. Project
//! (k,d) to the "shape" of this match: it depends on little of k,
//! especially because frame changes preserve quietness (see E.Raw.Q).
//! Join on that shape to a set of y's, computed as all static matches,
//! restricted to rays alive at the spine-wide level through the earliest
//! stamp our challenges would use the shape. After joining to a particular
//! context the choices can be much more restricted or none.

use super::*;
use crate::joins::factor::{self, Engine, Step};
use match_mark::{DEMAND, LINK, RAY, shape};

const NAME: &str = "ang/E/Shapes";

pub(super) struct Shapes {
    /// Challenge claim row → shape ID.
    shapes: BTreeMap<String, Table>,
    /// Challenge claim row → context link.
    contexts: BTreeMap<String, Tm>,
    /// Shape ID → set ID.
    set: Table,
    /// (Set ID, y)
    members: Table,
}

impl Shapes {
    pub fn cite(&self, c: &Context, s: &mut Session, a: Atom, d: Tm) {
        // Activate the mask bans once per marker challenge. Supply
        // token index literally to avoid proving the binary search.
        let n = self.shapes[s.name()].n();
        let token = c.mask().token(self.contexts[s.name()], s.rank());
        let ids = Column::from_fn(s.ix().w(), n, |j| Bv::new(s.ix().w(), j));
        let ts = crate::relational_algebra::Program::new(&[s.ix()], &[token])
            .eval(n, &[&ids])
            .pop()
            .unwrap();
        let r = s.cite(a, mask::NAME, Table::intern(ts).row(s.ix()));
        s.activate(r);

        let ord = self.shapes[s.name()].row(s.ix());
        let rule = s.cite(a, NAME, ord.app(d));
        s.activate(rule);
        let y = a.key().extract(LINK, RAY);
        s.scan(self.members.rank(self.set.row(ord).app(y)));
    }
}

fn build(
    pack: &mut Pack,
    groups: &BTreeMap<Pred, Group>,
    layout: &replay::Layout,
    sw: usize,
) -> (Shapes, Table, Table) {
    let matcher = layout.matcher.as_ref().unwrap();
    let life = &layout.death.as_ref().unwrap().1;

    let mut ord = HashMap::new();
    let mut earliest = vec![];
    let mut sets = vec![];
    let mut catalog = Column::new(sw);
    let mut shapes = BTreeMap::new();
    let mut contexts = BTreeMap::new();
    let mut all = 0;
    let mut alive = 0;

    // Iterate retained marker challenges in reason groups. Payload
    // (Output::add): job index low + demand. Challenge rank exceeds
    // job base, with predecessor covered by RWL on this spine. So does
    // minimum such predecessor per shape. Diagnostics count candidates
    // before time truncation, after, and after remaining RWL bans.
    for g in groups.values() {
        for part in &g.parts {
            if !matches!(part.why, Why::HasMark | Why::SymMark | Why::BeatMark) {
                continue;
            }
            let keys = g.key.data();
            let ranks = g.rank.data();
            let mut ids = vec![];
            for (j, data) in part.payload.data().iter().enumerate() {
                let k = keys.get(part.seg.off + j).resize(LINK);
                let d = data.extract(32, DEMAND);
                let prev = ranks.get(part.seg.off + j).to_usize() - 1;
                matcher.get(&k, &d, |shape, hits| {
                    let ix = *ord.entry(shape.clone()).or_insert_with(|| {
                        let ix = catalog.len();
                        catalog.push(&shape);
                        earliest.push(prev);
                        sets.push(hits.to_vec());
                        ix
                    });
                    earliest[ix] = prev.min(earliest[ix]);
                    ids.push(ix);
                    all += hits.len();
                    alive += hits.iter().filter(|&&y| life[y] > prev).count();
                });
            }
            let ix = Tm::var(bits(ids.len()), 1);
            contexts.insert(
                part.seg.name.clone(),
                g.key.row(part.seg.global(g.key.n(), ix)).resize(LINK),
            );
            shapes.insert(part.seg.name.clone(), ids);
        }
    }

    let n = catalog.len();
    let rw = pack.rank_w();
    let ranks = Table::intern(Column::from_fn(rw, n, |i| Bv::new(rw, earliest[i])));
    let catalog = Table::intern(catalog);

    let mut map = HashMap::new();
    let mut ids = vec![];
    for (i, mut xs) in sets.into_iter().enumerate() {
        xs.retain(|&y| life[y] > earliest[i]);
        let m = map.len();
        ids.push(*map.entry(xs).or_insert(m));
    }
    let ns = map.len();
    let bw = bits(ns.saturating_sub(1));
    let set = Table::intern(Column::from_fn(bw, n, |i| Bv::new(bw, ids[i])));
    let mut sets = vec![vec![]; ns];
    for (xs, i) in map {
        sets[i] = xs;
    }

    let mut pairs = Column::new(bw + RAY);
    for (i, xs) in sets.iter().enumerate() {
        let hi = Bv::new(bw, i);
        for &y in xs {
            pairs.push(&hi.app(&Bv::new(RAY, y)));
        }
    }
    let members = Table::intern(pairs);

    let joined: usize = shapes.values().flatten().map(|&i| sets[ids[i]].len()).sum();
    eprintln!(
        "{NAME} {n} shapes {ns} sets {} members (static {all}, joined {joined}, post-RWL {alive})",
        members.n()
    );
    let w = catalog.bits();
    let shapes = shapes
        .into_iter()
        .map(|(name, v)| (name, Table::intern(Column::from_fn(w, v.len(), |i| Bv::new(w, v[i])))))
        .collect();
    (Shapes { shapes, set, members, contexts }, catalog, ranks)
}

pub(super) fn register(
    pack: &mut Pack,
    i: &Instance,
    groups: &BTreeMap<Pred, Group>,
    layout: &replay::Layout,
) -> Option<Shapes> {
    if layout.node {
        return None;
    }
    let pred = "E.Sym";
    let key = i.schema.key(pred);
    let k = key.resize(LINK);
    let y = key.extract(LINK, RAY);
    let sw = shape(i, k, Tm::zero(DEMAND)).w();
    let (result, catalog, ranks) = build(pack, groups, layout, sw);

    let ix = Tm::var(catalog.bits() + DEMAND, 1);
    let d = ix.resize(DEMAND);
    let ord = ix.extract(DEMAND, catalog.bits());
    let guard = shape(i, k, d).eqb(catalog.row(ord));
    let wants = i.scalars["E.wants"].at(&[k, d, y]);
    let member = result.members.has(result.set.row(ord).app(y));
    let rank = ranks.row(ord);
    let guide = Guide::new(i);

    pack.add(
        NAME,
        Claim {
            pred: pred.into(),
            ix_w: ix.w(),
            rank,
            priority: 10,
            valid: ord.below(catalog.n()),
            guard,
            effect: wants.not().or(member),
        },
        move |s| {
            let a = s.root();
            s.project(a, "E.SymStatic");
            s.scan(ord);
            let r = s.cite(a, "E.RWL", rank.app(k.resize(7)));
            s.activate(r);
            guide.mark(s, a, d);
            s.scan(y);
        },
    );
    Some(result)
}

/// Cheaper compact proof script for SymMark challenges, whose
/// Sym → Pair marking demands can have many static candidates.
pub(super) fn optimize<'a>(p: &mut Pack<'a>, c: &Rc<Context<'a>>) {
    if c.prefix != "E" {
        return;
    }
    let Some(g) = c.groups.get(&Pred::Sym) else {
        return;
    };
    for part in &g.parts {
        if !matches!(part.why, Why::SymMark) {
            continue;
        }
        let c = c.clone();
        p.certify_with_dynamic(&part.seg.name, move |b| {
            factor::prove_dynamic(b.query(), |e| script(e, b, &c))
        });
    }
}

fn script(e: &mut Engine, b: &crate::band_claims::Builder, c: &Context) -> Step {
    let rows = e.scan(b.ix())?;
    let call = &b.calls()[0];
    let pair = call.atoms[0].key();
    let k = b.key().resize(LINK);
    let x = b.key().extract(LINK, RAY);
    let gap = pair.extract(LINK + RAY, 4);
    let y = pair.extract(LINK + RAY + 4, RAY);

    // Activate shape, time, and mask bans.
    for &j in &call.guarded {
        e.learn(&rows, b.query().rules[j].guard)?;
    }
    let mut activate = |name: &str| -> Step<_> {
        let (j, t) = b
            .origins()
            .iter()
            .enumerate()
            .find_map(|(j, o)| {
                let crate::band_claims::Origin::Claim(_, n, t) = o else {
                    return None;
                };
                (n == name).then_some((j, *t))
            })
            .unwrap();
        e.learn(&rows, b.query().rules[j].guard)?;
        Ok(t)
    };
    activate("E.RWL")?;
    let token = activate(mask::NAME)?;
    activate(NAME)?;

    // Any witness y would belong to the shape list.
    let shapes = c.shapes.as_ref().unwrap();
    let ord = shapes.shapes[b.name()].row(b.ix());
    let set = shapes.set.row(ord);
    let member = e.scan(shapes.members.rank(set.app(y)))?;
    let member = e.tighten(&member)?;
    let member = e.select(&member, &[set, y])?;

    // For each (context, stamp, shape set), filter out banned symbols.
    let (id, rows, keys) = e.index_keys(&rows, &[k, b.rank(), token, set])?;
    let candidates = e.join(&keys, &member, &[set])?;
    let candidates = e.tighten_dynamic(&candidates)?;

    // Return to individual reasons. Add gap choices via zone shape.
    let zone = |ray| c.instance.scalars["E.zone"].at(&[k, ray]).resize(4);
    let zones = e.scan(zone(x).app(zone(y)).app(gap))?;
    let zones = e.tighten(&zones)?;

    // Add gap options before individual rays. For each candidate
    // group (id, zone of y), expand rows by possible gaps; then
    // restore the ray field and finish static and dynamic checks.
    let (group, candidates, bins) = e.index_keys(&candidates, &[id, zone(y)])?;
    let here = e.join(&rows, &bins, &[id])?;
    let choices = e.join(&here, &zones, &[zone(x), zone(y)])?;
    let choices = e.tighten(&choices)?;
    let end = e.join(&choices, &candidates, &[group])?;
    e.tighten_dynamic(&end)?;
    Ok(())
}
