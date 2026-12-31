//! Incremental arc in a fixed epoch.
//!
//! At each anchor y try to retain old witnesses. For newly initialized
//! rows, take default witnesses from a lane-wide predictor prepared at
//! the beginning of the epoch (for exits and gap challenges). Failures
//! are retried against the whole relevant bucket.
//!
//! Assume monotone premise changes: pair tables shrink, relation only
//! gets tighter, rows don't reappear. This lets watches skip some checks.
//! Markers fixed at initial sweep per row. Won't need split persistence.
//!
//! Log each loss to one unmet challenge. Regardless of this untrusted
//! incremental procedure, demanded reasons will be checked in the
//! generated proof; it does not need to replay watchers.
//!
//! An anchor only needs to re-check its witnesses on (1) row shrink,
//! (2) loss in the anchor ray’s row of the root relation (restricted to
//! surviving rays), (3) loss in one of its dyad rows. The relation can
//! only change before the first sweep in a saturate call; its snapshot
//! remains usable after more AC calls within saturate compact lane rows.
//! `stale` flags relation rows changed on surviving rays since epoch
//! setup (so predictors may need checking against the relation after all).

use super::{
    super::{arc, rows},
    *,
};

#[derive(Default)]
pub(super) struct Cache {
    tracks: Option<Tracks>,
    cells: HashMap<(I, u128), Cell>,

    counts: Vec<Vec<u32>>,
}

struct Delta<'a> {
    a: &'a Dyads,
    changed: Vec<bool>, // per pipe
    count: Vec<u32>,
    any: bool,
}

impl<'a> Delta<'a> {
    fn row(&self, ord: u16) -> &'a [u16] {
        let n = self.a.ps.len() + 1;
        &self.a.mat[ord as usize * n..][..n]
    }

    fn diff(a: &'a Dyads, prev: &[u32]) -> Self {
        let n = a.ps.len() + 1;
        let mut count = vec![0; a.ord.len()];
        for (row, &p) in a.mat.chunks_exact(n).skip(1).zip(&a.ps) {
            // sum of gap masks (strictly decreases on any deletion)
            count[p] = row.iter().map(|&m| m as u32).sum();
        }
        let changed: Vec<_> =
            count.iter().enumerate().map(|(i, c)| prev.get(i) != Some(c)).collect();
        Self { a, any: changed.iter().any(|&b| b), changed, count }
    }
}

// Exit key: (side, cell odd zone, left or right tone-pair). Width2*6*256.
// Anchor in even zone: adjacent cell requested. Candidate:
//  - odd zone itself if a change, OR
//  - even zone at further boundary.
// Required gap is 1 (or 11), except 2 (or 10) between boundaries.
fn key(d: I, tone: I, side: I, candidate: bool) -> I {
    let cell = if d % 2 == 1 {
        d
    } else if (side == 1) ^ candidate {
        d + 1
    } else {
        (d + 11) % 12
    };
    side + 2 * (cell / 2 + 6 * tone)
}
const KEYS: I = 2 * 6 * 256;

const N: I = 14;

/// Exit and gap requests need a candidate in one bucket
/// and a definite nonzero gap. A gap request uses its zone
/// as bucket; exit buckets further distinguish tones.
fn exit_delta(side: I, d: I, x: I) -> I {
    let k = if (d | x) & 1 == 0 { 2 } else { 1 };
    if side == 0 { 12 - k } else { k }
}

fn offset(d: I, x: I) -> I {
    (x + 12 - d) % 12
}

/// Symbols indexed relative to epoch start. Index 0 reserved for
/// sentinel "not a candidate" (always dead).
#[derive(Default, Clone)]
struct Rider {
    global: I,
    pipe: [u16; 2],
    zone: u8,
    exit: [u16; 2],
    pos: u16, // current column in mat
    weight: u32,
    changed: bool,
    stale: bool,
    first: [u16; N], // gap then exit
}

#[derive(Default)]
struct Track {
    rays: Vec<Rider>,
    gaps: [Vec<u16>; 12],
    exits: Vec<Vec<u16>>,
    order: Vec<u16>,
    mat: Mat,
    any: bool,
}

impl Track {
    fn prepare(&mut self, l: &LaneX, id: &[u16]) {
        let cold = self.rays.is_empty();
        if cold {
            self.rays.push(Rider::default());
            for (&x, &j) in l.rays.iter().zip(&l.ids) {
                self.rays.push(Rider {
                    global: j,
                    zone: x.d as u8,
                    pipe: x.q.map(short),
                    ..Default::default()
                });
            }
        }

        // To track losses on surviving pairs, don't count symbols
        // that have just vanished from lane universe.
        if self.mat.stride > 0 && self.mat.n != l.ids.len() {
            let mut kept = vec![false; self.mat.n];
            for &j in &l.ids {
                kept[self.rays[id[j] as I].pos as I] = true;
            }
            let gone: Vec<_> = (0..kept.len()).filter(|&i| !kept[i]).collect();
            for &j in &l.ids {
                let x = &mut self.rays[id[j] as I];
                let row = self.mat.row(x.pos);
                let cost: u32 = gone.iter().map(|&i| row[i].count_ones()).sum();
                x.weight -= cost;
            }
        }

        let mut wt = vec![u32::MAX; l.ids.len()];
        self.mat.fill(l, &mut wt);
        self.any = false;
        for (i, (&j, w)) in l.ids.iter().zip(wt).enumerate() {
            let x = &mut self.rays[id[j] as I];
            x.changed = !cold && x.weight != w;
            x.stale |= x.changed;
            x.weight = w;
            x.pos = i as u16;
            self.any |= x.changed;
        }

        // Removed symbols can be queried in branchless loops. Keep
        // positions in bounds (they will always show as dead).
        for r in &mut self.rays {
            if r.pos as I >= l.ids.len() {
                r.pos = 0;
            }
        }
        if !cold || l.rays.is_empty() {
            return;
        }

        self.order = (1..self.rays.len()).map(short).collect();
        self.order.sort_by_key(|&i| std::cmp::Reverse(self.rays[i as I].weight));
        self.exits = vec![vec![]; KEYS];
        let sp = l.sp();
        for &i in &self.order {
            let r = &mut self.rays[i as I];
            let d = r.zone as I;
            let tone = arc::quiet(sp, l.rays[r.pos as I]);
            self.gaps[d].push(i);
            for side in 0..2 {
                r.exit[side] = key(d, tone[side], side, false) as u16;
                if d % 2 == 0 || tone[0] != tone[1] {
                    self.exits[key(d, tone[1 - side], side, true)].push(i);
                }
            }
        }
        // Predict gap and exit witnesses by strongest-first
        // (degree heuristic), subject only to the relation.
        for k in 1..self.rays.len() {
            let r = &self.rays[k];
            let d = r.zone as I;
            let row = self.mat.row(r.pos);
            let mut first = [0; N];
            for b in 0..12 {
                if b == d {
                    first[b] = k as u16;
                    continue;
                }
                let delta = offset(d, b);
                if let Some(&x) = self.gaps[b]
                    .iter()
                    .find(|&&x| row[self.rays[x as I].pos as I] >> delta & 1 != 0)
                {
                    first[b] = x;
                }
            }

            for side in 0..2 {
                for &x in &self.exits[r.exit[side] as I] {
                    let s = &self.rays[x as I];
                    if row[s.pos as I] >> exit_delta(side, d, s.zone as I) & 1 != 0 {
                        first[12 + side] = x;
                        break;
                    }
                }
            }
            self.rays[k].first = first;
        }
    }
}

struct Tracks {
    lanes: Vec<Track>,
    id: Vec<u16>,
}
pub(super) struct Reach(bool);

impl Cache {
    /// Refresh the relation snapshot at start of saturate
    /// (relation itself then fixed except compactions).
    pub(super) fn reach(&mut self, s: &Solver) -> Reach {
        let ls = &s.net.ls;
        let Tracks { lanes, id } = self.tracks.get_or_insert_with(|| {
            let mut id = vec![0; rays().len()];
            for l in ls {
                for (i, &j) in l.ids.iter().enumerate() {
                    id[j] = short(i + 1);
                }
            }
            Tracks { id, lanes: ls.iter().map(|_| Track::default()).collect() }
        });
        let mut pairs: Vec<_> = ls.iter().zip(lanes).collect();
        pairs.sort_by_key(|p| std::cmp::Reverse(p.0.ids.len()));
        par(&mut pairs, || (), |_, _, (l, t)| t.prepare(l, id));
        Reach(true)
    }
}

#[derive(Default)]
struct Mat {
    stride: I,
    n: I,
    data: Vec<u16>,
}
impl Mat {
    fn row(&self, i: u16) -> &[u16] {
        &self.data[i as I * self.stride..][..self.n]
    }

    /// Dense gap-mask layout. Unpack columns in short runs of
    /// equal slot. slot pairs and cmp give the concrete gap bit.
    fn fill(&mut self, l: &LaneX, wt: &mut [u32]) {
        let n = l.ids.len();
        self.n = n;
        let Some(rel) = &l.rel else {
            self.data.clear();
            self.data.resize(n, 4095);
            self.stride = 0;
            return;
        };

        self.stride = n;
        self.data.resize(n * n, 0);
        wt.fill(0);

        let slots: Vec<_> = l.rays.iter().map(|x| x.slot()).collect();
        for (b, cols) in rel.batch.iter().enumerate() {
            let lo = b * B;
            let end = n.min(lo + B);
            let mut j = lo;
            let mut chunks = vec![];
            while j < end {
                let mut k = j + 1;
                while k < end && k % 64 != 0 && slots[k] == slots[j] {
                    k += 1;
                }
                chunks.push((j - lo, k - lo, slots[j]));
                j = k;
            }
            for (((bits, w), &s), row) in
                cols.iter().zip(wt.iter_mut()).zip(&slots).zip(self.data.chunks_exact_mut(n))
            {
                {
                    *w += bits.iter().flat_map(|b| &b.0).map(|x| x.count_ones()).sum::<u32>();
                }
                for &(start, end, d) in &chunks {
                    let out = &mut row[lo + start..lo + end];
                    let [mut a, mut b, mut c] = from_fn(|k| bits[k].0[start / 64] >> (start % 64));
                    let [p, q, r] = from_fn(|k| 1u16 << ((2 * d + 13 - 2 * s - k) % 12));
                    let mut full = out.chunks_exact_mut(16);
                    for v in full.by_ref() {
                        for i in 0..16 {
                            v[i] = ((a as u16 >> i & 1) * p)
                                | ((b as u16 >> i & 1) * q)
                                | ((c as u16 >> i & 1) * r);
                        }
                        a >>= 16;
                        b >>= 16;
                        c >>= 16;
                    }
                    for x in full.into_remainder() {
                        *x = (a as u16 & 1) * p | (b as u16 & 1) * q | (c as u16 & 1) * r;
                        a >>= 1;
                        b >>= 1;
                        c >>= 1;
                    }
                }
            }
        }
    }
}

// Possible nonzero gaps by anchor and candidate zones for a mark.
fn gaps(d: I, x: I) -> u16 {
    let delta = (x + 12 - d) % 12;
    let mut m = 1 << delta;
    if d % 2 == 1 && x % 2 == 1 {
        m |= (1 << ((delta + 1) % 12)) | (1 << ((delta + 11) % 12));
    }
    m & !1
}

struct Tables {
    marker: [[[u16; 12]; 12]; 2],
    negs: [u16; 4096],
}
fn tables() -> &'static Tables {
    static T: OnceLock<Tables> = OnceLock::new();
    T.get_or_init(|| {
        let negs = from_fn(|x| bits(x as u64).map(|d| 1 << neg(d)).sum());
        Tables {
            negs,
            marker: from_fn(|r| {
                from_fn(|d| {
                    from_fn(|x| {
                        let m = gaps(d, x);
                        if r == 1 { negs[m as I] } else { m }
                    })
                })
            }),
        }
    })
}

#[derive(Default)]
struct Obligation {
    need: Need,
    pool: Vec<u16>,
}

struct Cell {
    previous: I,
    anchors: Vec<u16>,
    marks: Vec<Obligation>,
    /// For each anchor y: 14 predictor slots and a marker cursor list.
    /// Slot contents: candidate in relevant bucket or dead sentinel.
    /// In-gap-equal-to-y slot ignored.
    watch: Vec<u16>,
}

impl Cell {
    fn new(tr: &Tracks, w: &rows::Work, q: &rows::Input) -> Self {
        let anchors: Vec<_> = q.ix.iter().map(|&i| tr.id[w.ids[i]]).collect();
        let mut marks: Vec<_> =
            q.need.iter().map(|&need| Obligation { need, pool: vec![] }).collect();
        let t = &tr.lanes[w.k.sp];
        let n = N + marks.len();
        let mut watch = vec![0; n * anchors.len()];
        let mut hit = vec![0; t.rays.len()];
        for ((&y, &m), row) in anchors.iter().zip(&q.hit).zip(watch.chunks_exact_mut(n)) {
            row[..N].copy_from_slice(&t.rays[y as I].first);
            hit[y as I] = m;
            for j in bits(m & !q.twice) {
                row[N + j] = u16::MAX;
            }
        }
        if !marks.is_empty() {
            for &x in &t.order {
                for j in bits(hit[x as I]) {
                    marks[j].pool.push(x);
                }
            }
        }
        Self { previous: I::MAX, anchors, marks, watch }
    }
}

#[derive(Copy, Clone, Default)]
struct Slot {
    col: u16,
    p: u16,
    q: u16,
    zone: u8,
    // 0 dead, 1 current, 2 dirty
    state: u8,
}

struct Anchor<'a> {
    d: I,
    a: &'a [u16],
    b: &'a [u16],
    slots: &'a [Slot],
    rev: [bool; 2],
    mask: &'a [u16],
}

#[derive(Clone, Copy)]
struct Shift(I, I, I);

impl Anchor<'_> {
    fn shift(&self, g: I) -> Shift {
        Shift(
            g,
            if self.rev[0] { (12 - g) % 12 } else { g },
            if self.rev[1] { (12 - g) % 12 } else { g },
        )
    }
    #[inline(always)]
    fn dyn_bit(&self, r: Shift, s: Slot) -> u16 {
        (self.a[s.p as I] >> r.1) & (self.b[s.q as I] >> r.2)
    }
    #[inline(always)]
    fn support(&self, r: Shift, s: Slot) -> bool {
        self.dyn_bit(r, s) & (self.mask[s.col as I] >> r.0) & 1 != 0
    }
    /// Repairing a gap witness
    fn seek(&self, x: &mut u16, r: Shift, pool: &[u16]) -> bool {
        if let Some(&i) = pool.iter().find(|&&i| {
            let s = self.slots[i as I];
            s.state != 0 && self.support(r, s)
        }) {
            *x = i;
            true
        } else {
            false
        }
    }
    /// Marker witness search cursor. If anchor itself counts
    /// and meets it, we handle this earlier.
    fn seek_mark(&self, k: &mut u16, pool: &[u16], all: bool) -> bool {
        if *k == u16::MAX {
            return true;
        }
        if !all && self.slots[pool[*k as I] as I].state != 0 {
            return true;
        }
        let t = tables();
        let scope = &t.marker[self.rev[0] as I][self.d];
        let flip = self.rev[0] ^ self.rev[1];

        let Some(i) = pool[*k as I..].iter().position(|&x| {
            let s = self.slots[x as I];
            if s.state == 0 {
                return false;
            }
            let ok = scope[s.zone as I] & self.a[s.p as I];
            if ok == 0 {
                return false;
            }
            let ok = self.b[s.q as I] & if flip { t.negs[ok as I] } else { ok };
            ok != 0 && self.mask[s.col as I] & (if self.rev[1] { t.negs[ok as I] } else { ok }) != 0
        }) else {
            return false;
        };
        *k += i as u16;
        true
    }

    /// Is this slot still supported? On unmodified relation,
    /// avoid mask lookup since both default and cached witnesses
    /// were chosen compatible there.
    #[inline(always)]
    fn retry(&self, rider: &Rider, all: bool, r: Shift, s: Slot) -> bool {
        !all || self.dyn_bit(r, s) & 1 != 0
            && (!rider.stale || self.mask[s.col as I] >> r.0 & 1 != 0)
    }

    fn fail(
        &self,
        t: &Track,
        rider: &Rider,
        all: bool,
        w: &mut [u16],
        marks: &[Obligation],
    ) -> Option<Need> {
        for side in 0..2 {
            let x = &mut w[12 + side];
            let pos = |s: Slot| self.shift(exit_delta(side, self.d, s.zone as I));
            let s = self.slots[*x as I];
            if s.state != 0 && self.retry(rider, all, pos(s), s) {
                continue;
            }
            let Some(&j) = t.exits[rider.exit[side] as I].iter().find(|&&i| {
                let s = self.slots[i as I];
                s.state != 0 && self.support(pos(s), s)
            }) else {
                return Some(12 + side as Need);
            };
            *x = j;
        }
        for (d, x) in w[..12].iter_mut().enumerate() {
            if d == self.d {
                continue;
            }
            let s = self.slots[*x as I];
            let r = self.shift(offset(self.d, d));
            if s.state != 0 && self.retry(rider, all, r, s) {
                continue;
            }
            if !self.seek(x, r, &t.gaps[d]) {
                return Some(d as Need);
            }
        }
        for (m, k) in marks.iter().zip(&mut w[N..]) {
            if !self.seek_mark(k, &m.pool, all) {
                return Some(m.need);
            }
        }
        None
    }
}

impl Cell {
    fn sweep(
        &mut self,
        w: &mut rows::Work,
        idx: &[I],
        ends: [&Delta; 2],
        tr: &Tracks,
        first: bool,
    ) -> Vec<(u32, Need)> {
        let t = &tr.lanes[w.k.sp];
        let size = w.row.count();
        let fresh = self.previous == I::MAX;
        let shrunk = self.previous != size;
        if !shrunk && !ends[0].any && !ends[1].any && !(first && t.any) {
            return vec![];
        }
        self.previous = size;
        let mut slots = vec![Slot::default(); t.rays.len()];
        let sp = book().sp[w.k.sp];
        let [a, b] = from_fn(|r| &ty(sp[r].t).perm[w.k.p[r].g.0]);
        for i in w.row.iter() {
            let y = tr.id[w.ids[i]] as I;
            let s = &t.rays[y];
            let p = a[s.pipe[0] as I];
            let q = b[s.pipe[1] as I];
            let dirty = fresh || ends[0].changed[p] || ends[1].changed[q] || (first && s.changed);
            slots[y] = Slot {
                col: s.pos,
                p: ends[0].a.ord[p] as u16,
                q: ends[1].a.ord[q] as u16,
                zone: s.zone,
                state: 1 + dirty as u8,
            };
        }
        let rev = w.k.p.map(|p| p.g.rev());
        let mut no = vec![];
        let watches = self.watch.chunks_exact_mut(N + self.marks.len());
        for (&y, row) in self.anchors.iter().zip(watches) {
            let i = y as I;
            let x = slots[i];
            if x.state <= !shrunk as u8 {
                continue;
            }
            let a = Anchor {
                d: x.zone as I,
                a: ends[0].row(x.p),
                b: ends[1].row(x.q),
                slots: &slots,
                rev,
                mask: t.mat.row(x.col),
            };
            let rider = &t.rays[i];
            if let Some(f) = a.fail(t, rider, x.state == 2, row, &self.marks) {
                no.push((small(rider.global), f));
                w.row.del(idx[rider.global]);
            }
        }
        no
    }
}

pub(super) fn step(s: &mut Solver, c: &mut Cache, r: &mut Reach) {
    let mut idx = vec![I::MAX; rays().len()];
    for l in &s.net.ls {
        for (i, &global) in l.ids.iter().enumerate() {
            idx[global] = i;
        }
    }

    let vs = &s.net.nodes.vs;
    let roots = &s.roots;
    c.counts.resize_with(vs.len(), Vec::new);
    let info: Vec<_> = vs
        .iter()
        .enumerate()
        .map(|(i, v)| Delta::diff(if !v.live() && i < 4 { &roots[i] } else { &v.a }, &c.counts[i]))
        .collect();

    let mut jobs: Vec<_> = rows::jobs(&mut s.net.ls, "", "")
        .into_iter()
        .map(|w| {
            let key = (w.half.unwrap_or(2), w.k.pack());
            (w, key, c.cells.remove(&key))
        })
        .collect();
    jobs.sort_by_key(|j| j.0.k.sp);
    c.cells.clear();
    let tracks = c.tracks.as_ref().unwrap();
    let failed = par(
        &mut jobs,
        || (),
        |_, _, (w, _, old)| {
            let ends = w.k.p.map(|p| &info[p.i]);
            let cell = old.get_or_insert_with(|| Cell::new(tracks, w, &w.input(vs, roots)));
            cell.sweep(w, &idx, ends, tracks, r.0)
        },
    );
    r.0 = false;
    c.counts = info.into_iter().map(|d| d.count).collect();

    let stamp = s.clock.tick();
    for ((w, key, cell), loss) in jobs.into_iter().zip(failed) {
        assert!(c.cells.insert(key, cell.unwrap()).is_none());
        if !loss.is_empty() {
            s.log.tape[w.k.sp].arc.push((w.k.pack(), small(stamp), loss));
        }
    }
    s.tidy();
}
