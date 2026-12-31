//! Forward square solver. Graph vertices and pairs not explicitly excluded
//! still needn't coexist; only the exclusions contribute to the certificate.
//!
//! * For a square to be possible, at each corner incident with a bar
//!   there must be a port allowed by `H` along **all** incident bars,
//!   with appropriate transports. This gives the domain.
//! * Required joints `J` constrain pairs of domains. Where a joint has a
//!   precondition, we use it as required if the bar's ray implies it.
//! * Conversely each surviving `H` entry needs a vote from such a domain,
//!   as every ray comes from a square. Similarly for `J`.
//!
//! This step doesn't use arc consistency with the joint constraints;
//! the only ports deleted beyond the local domain intersection are
//! supplied by the snapshot consumers. Thus a vote here is usually
//! necessary, not sufficient, even just for compatibility on the square.

use super::*;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering::Relaxed};

// === Logs ===

#[derive(Default)]
pub(super) struct History {
    pub(super) opens: Vec<Opening>,
    pub(super) votes: Vec<Voting>,
}
dump_impl!(History, opens, votes);

/// Square deletion. Reason is absent root ray or empty corner domain.
#[derive(Default)]
pub(super) struct Deaths {
    pub(super) epoch: I,
    pub(super) stamp: Stamp,
    pub(super) ray: Vec<(u32, u32)>,   // square and incidence
    pub(super) empty: Vec<(u32, u32)>, // square and corner
}
dump_impl!(Deaths, epoch, stamp, ray, empty);

/// Open a set of squares for a more focused analysis.
pub(super) struct Opening {
    pub(super) end: Stamp, // ending stamp as seen by snapshot consumers
    pub(super) deaths: Deaths,
    pub(super) live: Vec<u32>,       // whitelist of remaining squares
    pub(super) selected: Vec<Sheet>, // WL for selected squares
}
dump_impl!(Opening, end, deaths, live, selected);

/// Whitelist on active corners, and pairs along required incidences.
pub(super) struct Sheet {
    pub(super) sq: u32,
    pub(super) dom: [Vec<u64>; 4], // canonical ports on epoch front
    pub(super) pairs: Vec<Segment>,
}
dump_impl!(Sheet, sq, dom, pairs);

pub(super) struct Segment {
    pub(super) bar: u32,          // atlas id at side false
    pub(super) gate: bool,        // positive gate for this J?
    pub(super) js: Vec<[u32; 2]>, // domain indices
}
dump_impl!(Segment, bar, gate, js);

/// Square passes and vote losses.
pub(super) struct Voting {
    pub(super) deaths: Deaths,
    pub(super) end: Stamp,
    pub(super) lanes: Vec<Losses>,
}
dump_impl!(Voting, deaths, end, lanes);

#[derive(Default)]
pub(super) struct Losses {
    pub(super) root: Vec<u32>,                   // no vote in R
    pub(super) half: [Vec<(u64, Vec<u32>)>; 2],  // H losses not explained by R
    pub(super) joint: Vec<([u64; 2], Vec<u32>)>, // J losses not explained by H
    pub(super) gate: bool,
}
dump_impl!(Losses, root, half, joint, gate);

pub fn encode(p: Port) -> u64 {
    assert!(p.i < 1 << 24 && p.g.0 < 1 << 11);
    p.i as u64 | ((p.g.0 as u64) << 24)
}

enum Death {
    Ray(I),
    Empty(I),
}

impl Deaths {
    fn add(&mut self, sq: I, why: Death) {
        match why {
            Death::Ray(bar) => self.ray.push((small(sq), small(bar))),
            Death::Empty(u) => self.empty.push((small(sq), small(u))),
        }
    }
}

impl QScene {
    fn sheet(&self, n: &Net, sq: I) -> Sheet {
        Sheet {
            sq: small(sq),
            dom: from_fn(|u| self.dom[u].iter().copied().map(encode).collect()),
            pairs: self
                .arc
                .iter()
                .filter(|a| a.need)
                .map(|a| Segment {
                    bar: small(a.bar[0]),
                    gate: n.ls[a.id].join.as_ref().unwrap().want.is_some(),
                    js: a.j.iter().map(|(p, _)| p.map(small)).collect(),
                })
                .collect(),
        }
    }
}

// === Static bar list ===

#[derive(Clone, Copy)]
pub struct Incidence {
    pub u: [I; 2], // corners
    pub id: I,     // lane
    pub ray: I,    // atlas ray
    pub g: [G; 2],
    pub bar: [I; 2], // atlas bar ids
}

fn atlas_arcs() -> &'static [Vec<Incidence>] {
    static ARCS: OnceLock<Vec<Vec<Incidence>>> = OnceLock::new();
    ARCS.get_or_init(|| {
        // in base-atlas order
        let rays: Vec<_> = source()
            .rays()
            .into_iter()
            .enumerate()
            .flat_map(|(id, list)| list.into_iter().map(move |y| (id, y)))
            .collect();
        let mut serial = 0;
        (0..source().sel.len())
            .map(|sq| {
                let s = square(sq);
                let mut here: Vec<Incidence> = vec![];
                s.each(|i, c, _| {
                    for j in 0..2 {
                        if !pipe(c.t, c.p[j]).on() {
                            continue;
                        }
                        s.bar(i, j, |id, r, g, y| {
                            let u = from_fn(|k| if k == r { i } else { i ^ (1 << j) });
                            let ray = rays.binary_search(&(id, y)).unwrap();
                            if let Some(old) = here.iter_mut().find(|a| a.u == u && a.g == g) {
                                assert_eq!(old.ray, ray);
                                assert_eq!(old.bar[r], I::MAX);
                                old.bar[r] = serial;
                            } else {
                                let mut bar = [I::MAX; 2];
                                bar[r] = serial;
                                here.push(Incidence { u, id, ray, g, bar });
                            }
                            serial += 1;
                        });
                    }
                });
                assert!(here.iter().all(|a| !a.bar.contains(&I::MAX)));
                here
            })
            .collect()
    })
}

/// All bar incidences for one atlas square.
pub fn incidences(sq: I) -> &'static [Incidence] {
    &atlas_arcs()[sq]
}

// === Snapshot indexing ===

/// Give each orbit of valid ports an integer, dense within type.
struct Orbits {
    t: Vec<I>,
    bank: Vec<Vec<I>>,
    len: [I; 4],
    index: [Vec<I>; 4],
}

impl Orbits {
    fn new(n: &Net) -> Self {
        let index = from_fn(|t| {
            let mut out = vec![I::MAX; 1440];
            for (i, &g) in ty(t).sym.iter().enumerate() {
                out[g.0] = i;
            }
            out
        });
        let mut len = [0; 4];
        let mut which = vec![I::MAX; 1440];
        let bank = n
            .nodes
            .vs
            .iter()
            .enumerate()
            .map(|(i, v)| {
                if !v.live() {
                    return vec![];
                }
                for &g in &n.cos[i].gs {
                    which[g.0] = len[v.t];
                    len[v.t] += 1;
                }
                ty(v.t).sym.iter().map(|&g| which[n.cos[i].norm(g).0]).collect()
            })
            .collect();
        let t = n.nodes.vs.iter().map(|v| v.t).collect();
        Self { t, bank, len, index }
    }

    fn get(&self, p: Port) -> I {
        self.bank[p.i][self.index[self.t[p.i]][p.g.0]]
    }
}

/// Sparse transpose of one lane table. Vote storage has same shape as
/// the input, supplemented by a "vote entire column" flag.
struct Columns {
    vote: Vec<AtomicU64>,
    full: Vec<AtomicBool>,
    stride: I,
    offsets: Vec<I>,
    list: Vec<u32>,
}

impl Columns {
    fn new<T>(rows: &[(T, Bits)], nrays: I) -> Self {
        let mut offsets = vec![0; nrays + 1];
        for (_, mask) in rows {
            for x in mask.iter() {
                offsets[x + 1] += 1;
            }
        }
        for i in 0..nrays {
            offsets[i + 1] += offsets[i];
        }
        let mut place = offsets.clone();
        let mut list = vec![0; offsets[nrays]];
        for (i, (_, mask)) in rows.iter().enumerate() {
            for x in mask.iter() {
                list[place[x]] = small(i);
                place[x] += 1;
            }
        }
        let stride = nrays.div_ceil(64);
        Self {
            vote: vec_n(rows.len() * stride, |_| AtomicU64::new(0)),
            full: vec_n(nrays, |_| AtomicBool::new(false)),
            stride,
            offsets,
            list,
        }
    }

    fn column(&self, x: I) -> &[u32] {
        &self.list[self.offsets[x]..self.offsets[x + 1]]
    }

    fn vote(&self, x: I, row: I) {
        self.vote[row * self.stride + x / 64].fetch_or(1 << (x % 64), Relaxed);
    }

    fn full(&self, x: I) {
        self.full[x].store(true, Relaxed);
    }
    fn done(&self, x: I) -> bool {
        self.full[x].load(Relaxed)
    }
}

struct Mirror {
    h: [Columns; 2],
    j: Option<Columns>,
    inverse: [Vec<u32>; 2], // orbit -> H row
    dead: Vec<AtomicBool>,  // no votes at all for this ray
}

impl Mirror {
    fn new(l: &LaneX, orbits: &Orbits, joint: bool) -> Self {
        let n = l.rays.len();
        Self {
            h: from_fn(|r| Columns::new(&l.half[r], n)),
            j: l.join.as_ref().filter(|_| joint).map(|j| Columns::new(&j.rows, n)),
            inverse: from_fn(|r| {
                let mut rows = vec![u32::MAX; orbits.len[l.sp()[r].t]];
                for (i, &(p, _)) in l.half[r].iter().enumerate() {
                    rows[orbits.get(p)] = small(i);
                }
                rows
            }),
            dead: vec_n(n, |_| AtomicBool::new(true)),
        }
    }

    fn alive(&self, x: I) {
        self.dead[x].store(false, Relaxed);
    }
}

struct Index {
    orbits: Orbits,
    mirrors: Vec<Mirror>,
}

impl Index {
    fn new(n: &Net, joint: bool) -> Self {
        let orbits = Orbits::new(n);
        let mirrors = par(
            &mut n.ls.iter().collect::<Vec<_>>(),
            || (),
            |_, _, l| Mirror::new(l, &orbits, joint),
        );
        Self { orbits, mirrors }
    }
}

// === Domain kernel ===

#[derive(Clone, Copy)]
struct Need<'a> {
    half: &'a [(Port, Bits)],
    inverse: &'a [u32],
    columns: &'a Columns,
    x: I,
    side: (I, I), // arc, end
    g: G,         // side -> reference side frame
}

impl Need<'_> {
    fn rows(&self) -> &[u32] {
        self.columns.column(self.x)
    }

    fn test(&self, o: &Orbits, p: Port) -> Option<u32> {
        let i = self.inverse[o.get(p.compose(self.g))];
        (i != u32::MAX && self.half[i as I].1.get(self.x)).then_some(i)
    }
}

/// Reused per worker. Build domains. If the square may live, either
/// materialize as a QScene or just send votes.
struct Cluster<'a> {
    need: [Vec<Need<'a>>; 4],
    dom: [Vec<Port>; 4],
    rows: [Vec<u32>; 4],   // matching rows in domain × needs order
    locate: [Vec<u32>; 4], // map corner orbit back to domain idx
}

impl<'a> Cluster<'a> {
    fn new(idx: &Index) -> Self {
        let cap = *idx.orbits.len.iter().max().unwrap();
        Self {
            need: Default::default(),
            dom: Default::default(),
            rows: Default::default(),
            locate: from_fn(|_| vec![u32::MAX; cap]),
        }
    }

    fn run(
        &mut self,
        n: &'a Net,
        idx: &'a Index,
        sq: I,
        mut out: Option<&mut QScene>,
    ) -> Result<(), Death> {
        for v in &mut self.need {
            v.clear();
        }
        let arcs = incidences(sq);
        let mut joint = false;
        for (k, e) in arcs.iter().enumerate() {
            let lane = &n.ls[e.id];
            let m = &idx.mirrors[e.id];
            joint |= m.j.is_some();
            let Ok(x) = lane.ids.binary_search(&e.ray) else {
                return Err(Death::Ray(e.bar[0]));
            };
            for r in 0..2 {
                self.need[e.u[r]].push(Need {
                    half: &lane.half[r],
                    inverse: &m.inverse[r],
                    columns: &m.h[r],
                    x,
                    side: (k, r),
                    g: e.g[r].inv(),
                });
            }
        }

        // Non-materialized shortcuts:
        // * On degree-one corners, allow J votes even if the port has not
        //   survived H (over-approximation).
        // * If only H votes are needed and every target column for a corner
        //   already has all votes, we may stop at its first surviving port.
        let o = &idx.orbits;
        let record = out.is_some() || joint;
        for u in 0..4 {
            let need = &mut self.need[u];
            let dom = &mut self.dom[u];
            let rows = &mut self.rows[u];
            dom.clear();
            rows.clear();
            if need.is_empty() {
                continue;
            }
            if need.len() == 1 && out.is_none() {
                if need[0].rows().is_empty() {
                    return Err(Death::Empty(u));
                }
                continue;
            }

            let i = (0..need.len()).min_by_key(|&i| need[i].rows().len()).unwrap();
            need.swap(0, i);
            let (m, rest) = need.split_first_mut().unwrap();
            let back = m.g.inv(); // corner -> reference side
            for z in rest.iter_mut() {
                z.g = back.mul(z.g);
            }
            let stop = !record && m.columns.done(m.x) && rest.iter().all(|z| z.columns.done(z.x));

            'port: for &j in m.rows() {
                let off = rows.len();
                rows.push(j);
                let p = m.half[j as I].0;
                for z in rest.iter() {
                    let Some(i) = z.test(o, p) else {
                        rows.truncate(off);
                        continue 'port;
                    };
                    rows.push(i);
                }
                if record {
                    dom.push(p.compose(back));
                }
                if stop {
                    break;
                }
            }
            if rows.is_empty() {
                return Err(Death::Empty(u));
            }
        }

        if let Some(q) = out.as_deref_mut() {
            for u in 0..4 {
                q.ok[u].resize(self.dom[u].len(), true);
                q.dom[u] =
                    self.dom[u].iter().map(|p| Port { i: p.i, g: n.cos[p.i].norm(p.g) }).collect();
            }
            q.arc = arcs
                .iter()
                .map(|e| {
                    let lane = &n.ls[e.id];
                    let x = lane.ids.binary_search(&e.ray).unwrap();
                    let need = lane
                        .join
                        .as_ref()
                        .is_some_and(|j| j.want.as_ref().is_none_or(|w| w.get(x)));
                    QArc { id: e.id, x, bar: e.bar, u: e.u, h: Default::default(), need, j: vec![] }
                })
                .collect();
            for u in 0..4 {
                let need = &self.need[u];
                for (i, z) in need.iter().enumerate() {
                    let (k, r) = z.side;
                    q.arc[k].h[r] = self.rows[u].chunks(need.len()).map(|xs| xs[i] as I).collect();
                }
            }
        } else {
            for u in 0..4 {
                let need = &self.need[u];
                for z in need {
                    if z.side.1 == 0 {
                        idx.mirrors[arcs[z.side.0].id].alive(z.x);
                    }
                }
                match need.len() {
                    0 => (),
                    1 => need[0].columns.full(need[0].x),
                    _ => {
                        for rows in self.rows[u].chunks(need.len()) {
                            for (z, &j) in need.iter().zip(rows) {
                                z.columns.vote(z.x, j as I);
                            }
                        }
                    }
                }
            }
        }

        // Match joint entries back to domain indices.
        if !joint {
            return Ok(());
        }
        for u in 0..4 {
            for (i, &p) in self.dom[u].iter().enumerate() {
                self.locate[u][o.get(p)] = small(i);
            }
        }

        for (k, e) in arcs.iter().enumerate() {
            let Some(cols) = &idx.mirrors[e.id].j else {
                continue;
            };
            let lane = &n.ls[e.id];
            let x = lane.ids.binary_search(&e.ray).unwrap();
            if out.is_none() {
                if cols.done(x) {
                    continue;
                }
                if e.u.iter().all(|&u| self.dom[u].is_empty()) {
                    cols.full(x);
                    continue;
                }
            }
            let j = lane.join.as_ref().unwrap();
            'row: for &row in cols.column(x) {
                let ports = j.rows[row as I].0;
                let mut pair = [I::MAX; 2];
                for r in 0..2 {
                    let u = e.u[r];
                    if self.dom[u].is_empty() {
                        continue;
                    }
                    let i = self.locate[u][o.get(ports[r].compose(e.g[r]))];
                    if i == u32::MAX {
                        continue 'row;
                    }
                    pair[r] = i as I;
                }
                if let Some(q) = out.as_deref_mut() {
                    q.arc[k].j.push((pair, row as I));
                } else {
                    cols.vote(x, row as I);
                }
            }
        }

        for u in 0..4 {
            for &p in &self.dom[u] {
                self.locate[u][o.get(p)] = u32::MAX;
            }
        }
        Ok(())
    }
}

impl QScene {
    /// Send votes after the snapshot is restricted.
    fn send(&self, idx: &Index) -> Result<(), Death> {
        for u in 0..4 {
            if !self.dom[u].is_empty() && !self.ok[u].contains(&true) {
                return Err(Death::Empty(u));
            }
        }
        for e in &self.arc {
            let m = &idx.mirrors[e.id];
            m.alive(e.x);
            for r in 0..2 {
                for (&ok, &row) in self.ok[e.u[r]].iter().zip(&e.h[r]) {
                    if ok {
                        m.h[r].vote(e.x, row);
                    }
                }
            }
            if let Some(j) = &m.j {
                for &([a, b], row) in &e.j {
                    if self.ok[e.u[0]][a] && self.ok[e.u[1]][b] {
                        j.vote(e.x, row);
                    }
                }
            }
        }
        Ok(())
    }
}

// === Apply votes ===

/// Apply votes to a row. Log losses within the supplied 'interesting'
/// subset.
struct Apply<'a> {
    cols: &'a Columns,
    full: Vec<u64>,
}

impl<'a> Apply<'a> {
    fn new(cols: &'a Columns) -> Self {
        let mut full = vec![0; cols.stride];
        for x in 0..cols.full.len() {
            if cols.done(x) {
                full[x / 64] |= 1 << (x % 64);
            }
        }
        Self { cols, full }
    }

    fn run(&self, row: I, mask: &mut Bits, ids: &[I], interesting: impl Fn(I) -> u64) -> Vec<u32> {
        let mut log = vec![];
        for (k, m) in mask.0.iter_mut().enumerate() {
            let votes = self.full[k] | self.cols.vote[row * self.cols.stride + k].load(Relaxed);
            let lost = *m & !votes;
            if lost != 0 {
                *m &= votes;
                for i in bits(lost & interesting(k)) {
                    log.push(small(ids[k * 64 + i]));
                }
            }
        }
        log
    }
}

impl Mirror {
    fn apply(&self, o: &Orbits, l: &mut LaneX) -> Losses {
        let mut losses = Losses::default();

        let mut alive = Bits::new(self.dead.len());
        for (x, b) in self.dead.iter().enumerate() {
            if b.load(Relaxed) {
                losses.root.push(small(l.ids[x]));
            } else {
                alive.add(x);
            }
        }

        for r in 0..2 {
            let a = Apply::new(&self.h[r]);
            for (i, (p, mask)) in l.half[r].iter_mut().enumerate() {
                let log = a.run(i, mask, &l.ids, |k| alive.0[k]);
                if !log.is_empty() {
                    losses.half[r].push((encode(*p), log));
                }
            }
        }

        if let Some(cols) = &self.j {
            let j = l.join.as_mut().unwrap();
            losses.gate = j.want.is_some();
            let a = Apply::new(cols);
            for (i, (ps, mask)) in j.rows.iter_mut().enumerate() {
                let [u, v] = from_fn(|r| self.inverse[r][o.get(ps[r])]);
                if u == u32::MAX || v == u32::MAX {
                    mask.clear(); // all losses project to H
                    continue;
                }
                let log =
                    a.run(i, mask, &l.ids, |k| l.half[0][u as I].1.0[k] & l.half[1][v as I].1.0[k]);
                if !log.is_empty() {
                    losses.joint.push((ps.map(encode), log));
                }
            }
        }
        losses
    }
}

// === Top-level passes ===

impl History {
    pub(super) fn open(&mut self, n: &Net, clock: &mut Clock, want: impl Fn(I) -> bool) -> Board {
        let mut deaths = Deaths { stamp: clock.tick(), epoch: n.nodes.epoch, ..Deaths::default() };
        clock.reserve(60); // room for auxiliary whitelists
        let stamp = clock.tick();

        let idx = Index::new(n, true);
        let mut sq: Vec<_> = n.sq.iter().copied().filter(|&i| want(i)).collect();
        let scenes = par(
            &mut sq,
            || Cluster::new(&idx),
            |cl, _, &mut i| {
                let mut q = QScene::default();
                cl.run(n, &idx, i, Some(&mut q))?;
                let saved = q.sheet(n, i);
                Ok((q, saved))
            },
        );

        let mut rows = Vec::with_capacity(sq.len());
        let mut selected = vec![];
        let mut dead = vec![false; source().sel.len()];
        for (i, scene) in sq.into_iter().zip(scenes) {
            match scene {
                Ok((q, sheet)) => {
                    rows.push((i, Some(q)));
                    selected.push(sheet);
                }
                Err(why) => {
                    deaths.add(i, why);
                    dead[i] = true;
                    rows.push((i, None));
                }
            }
        }
        let live = n.sq.iter().copied().filter(|&i| !dead[i]).map(small).collect();
        self.opens.push(Opening { end: stamp, deaths, live, selected });
        Board { stamp, rows }
    }

    pub(super) fn vote(
        &mut self,
        n: &mut Net,
        clock: &mut Clock,
        board: Option<Board>,
        joint: bool,
    ) {
        let mut deaths = Deaths { stamp: clock.tick(), epoch: n.nodes.epoch, ..Deaths::default() };
        clock.reserve(60);
        let end = clock.tick();

        let idx = Index::new(n, joint);
        let mut take = vec![I::MAX; source().sel.len()];
        let rows = board.map(|b| b.rows).unwrap_or_default();
        for (k, &(i, _)) in rows.iter().enumerate() {
            take[i] = k;
        }

        let mut sq = std::mem::take(&mut n.sq);
        let outcome = par(
            &mut sq,
            || Cluster::new(&idx),
            |cl, _, &mut i| {
                if take[i] == I::MAX {
                    Some(cl.run(n, &idx, i, None))
                } else {
                    Some(rows[take[i]].1.as_ref()?.send(&idx))
                }
            },
        );
        for (i, result) in sq.into_iter().zip(outcome) {
            match result {
                None => (), // already excluded
                Some(Ok(())) => n.sq.push(i),
                Some(Err(why)) => deaths.add(i, why),
            }
        }

        let lanes = par(&mut n.ls, || (), |_, id, lane| idx.mirrors[id].apply(&idx.orbits, lane));
        self.votes.push(Voting { deaths, end, lanes });
    }
}

pub mod cache;
