//! Cache for repeated q (H-only square votes within one epoch).
//!
//! Same calculation as the un-cached q vote in solve.rs; the changes
//! from there are:
//!
//! * Bit matrix transpose, for scanning changing input cheaply.
//! * Cache incidences and partial bijections between rows at a corner.
//! * When voting to H, try only cells which might have lost support.
//!   Indeed every H bit still in the domain must have had a support
//!   in the previous vote (or the cache is cold); a support can only
//!   be lost due to square death, or a lost bit of a neighbor column.
//!
//! `setup` computes this incidence graph, valid as long as ray, row,
//! and square domains only shrink (no epoch change). A column refers
//! to lane, side and ray; at each of its occurrences among the
//! squares, `tests` records the other columns needed (and relative
//! transforms) at that corner.
//!
//! Each `vote` first snapshots current H columns and changes since
//! last snapshot (`read`). Then:
//!
//! 1. Check square feasibility (`check`).
//! 2. Send votes back to H (`ban`).
//! 3. Apply vote losses to the lanes and record them (`apply`).

use super::*;

#[derive(Default)]
pub struct Cache(Option<Graph>);

impl Cache {
    pub fn vote(&mut self, file: &mut SquareData, n: &mut Net, clock: &mut Clock) {
        self.0.get_or_insert_with(|| Graph::setup(n)).vote(file, n, clock);
    }
}

struct Graph {
    epoch: I,
    cold: bool,
    side: Vec<Rows>, // index 2*lane+side
    col: Vec<Column>,
    tests: Vec<Test>,
    map: Vec<Perm>,
    scene: Vec<Scene>,
    prev: Vec<bool>, // squares alive after last vote
}

struct Rows {
    lo: I,
    len: I,
    index: HashMap<Port, I>, // static H row indices
    now: Vec<I>,             // current H row index (if present)
}

struct Column {
    ray: I,
    x: I,                  // current ray index or MAX
    at: Vec<(u32, Slice)>, // (square, tests slice)
    here: Bits,            // current H column on static rows
    lost: Vec<u32>,        // deleted since previous snapshot
}

#[derive(Clone, Copy)]
struct Slice(u32, u32);

impl Slice {
    fn empty(self) -> bool {
        self.0 == self.1
    }
    fn tests(self, g: &Graph) -> &[Test] {
        &g.tests[self.0 as I..self.1 as I]
    }
}

struct Test {
    col: u32,
    map: u32,
}

struct Perm {
    fwd: Vec<u32>,
    bwd: Vec<u32>,
}

#[derive(Default)]
struct Scene {
    bars: Vec<(u32, u32)>,            // (column (side 0), atlas bar)
    pivot: [Option<(u32, Slice)>; 4], // reference column at each corner
}

impl Graph {
    fn setup(n: &Net) -> Self {
        let mut side = vec![];
        let mut col = vec![];
        for l in &n.ls {
            for half in &l.half {
                side.push(Rows {
                    lo: col.len(),
                    len: l.ids.len(),
                    index: half.iter().enumerate().map(|(i, (p, _))| (*p, i)).collect(),
                    now: vec![I::MAX; half.len()],
                });
                col.extend(l.ids.iter().map(|&ray| Column {
                    ray,
                    x: I::MAX,
                    at: vec![],
                    here: Bits::new(half.len()),
                    lost: vec![],
                }));
            }
        }

        let mut scene = vec_n(source().sel.len(), |_| Scene::default());
        let mut tests = vec![];
        let mut which = HashMap::new();
        let mut map = vec![];
        let mut corner: [Vec<_>; 4] = Default::default();
        'square: for &i in &n.sq {
            let s = &mut scene[i];
            for c in &mut corner {
                c.clear();
            }
            s.bars.reserve(incidences(i).len());
            for e in incidences(i) {
                let a = 2 * e.id;
                let Ok(x) = n.ls[e.id].ids.binary_search(&e.ray) else {
                    s.bars.push((u32::MAX, small(e.bar[0])));
                    continue 'square; // square dead on first vote
                };
                s.bars.push((small(side[a].lo + x), small(e.bar[0])));
                for r in 0..2 {
                    corner[e.u[r]].push((a + r, side[a + r].lo + x, e.g[r]));
                }
            }
            for (u, c) in corner.iter().enumerate() {
                let mut best = I::MAX;
                for (j, &(a, x, g)) in c.iter().enumerate() {
                    let lo = small(tests.len());
                    for (k, &(b, y, h)) in c.iter().enumerate() {
                        if k == j {
                            continue;
                        }
                        // g,h map corner to endpoint; a-side port p
                        // corresponds to b-side p g h⁻¹.
                        let t = g.mul(h.inv());
                        let id = *which.entry((a, b, t)).or_insert_with(|| {
                            map.push(Perm::new(n, a, &side[b], t));
                            small(map.len() - 1)
                        });
                        tests.push(Test { col: small(y), map: id });
                    }
                    let z = Slice(lo, small(tests.len()));
                    col[x].at.push((small(i), z));
                    let cost = side[a].index.len();
                    if cost < best {
                        s.pivot[u] = Some((small(x), z));
                        best = cost;
                    }
                }
            }
        }
        Self {
            epoch: n.nodes.epoch,
            cold: true,
            prev: vec![false; scene.len()],
            side,
            col,
            tests,
            map,
            scene,
        }
    }
}

impl Perm {
    fn new(n: &Net, a: I, b: &Rows, g: G) -> Self {
        let mut bwd = vec![u32::MAX; b.index.len()];
        let mut fwd = vec![];
        for (i, &(p, _)) in n.ls[a / 2].half[a % 2].iter().enumerate() {
            let q = Port { i: p.i, g: n.cos[p.i].norm(p.g.mul(g)) };
            if let Some(&j) = b.index.get(&q) {
                assert_eq!(bwd[j], u32::MAX);
                bwd[j] = small(i);
                fwd.push(small(j));
            } else {
                fwd.push(u32::MAX);
            }
        }
        Self { fwd, bwd }
    }
}

// ---- Read current columns ----

/// Transpose a 64×64 bit matrix, one index bit at a time.
#[inline]
fn transpose(a: &mut [u64; 64]) {
    #[inline(always)]
    fn stage<const D: usize>(a: &mut [u64; 64]) {
        // Swap row/column index bits (at place-value D).
        let mask = u64::MAX / ((1 << D) + 1);
        for j in (0..64).step_by(2 * D) {
            for k in 0..D {
                let u = j + k;
                let v = u + D;
                let x = ((a[u] >> D) ^ a[v]) & mask;
                a[u] ^= x << D;
                a[v] ^= x;
            }
        }
    }
    stage::<1>(a);
    stage::<2>(a);
    stage::<4>(a);
    stage::<8>(a);
    stage::<16>(a);
    stage::<32>(a);
}

impl Rows {
    fn read(&mut self, cols: &mut [Column], l: &LaneX, r: I) {
        self.now.fill(I::MAX);
        for (i, &(p, _)) in l.half[r].iter().enumerate() {
            self.now[self.index[&p]] = i;
        }
        let mut live = vec![];
        for c in cols {
            // Columns whose ray died are never read again
            // (except checking x); they need no loss list.
            if l.ids.get(live.len()) == Some(&c.ray) {
                c.x = live.len();
                c.lost.clear();
                live.push(c);
            } else {
                c.x = I::MAX;
            }
        }
        assert_eq!(live.len(), l.ids.len());

        for (w, cols) in live.chunks_mut(64).enumerate() {
            for (v, rows) in self.now.chunks(64).enumerate() {
                let mut a = [0; 64];
                for (m, &i) in a.iter_mut().zip(rows) {
                    if i != I::MAX {
                        *m = l.half[r][i].1.0[w];
                    }
                }
                transpose(&mut a);
                for (c, &y) in cols.iter_mut().zip(&a) {
                    let old = c.here.0[v];
                    if old != y {
                        for i in bits(old & !y) {
                            c.lost.push(small(64 * v + i));
                        }
                        c.here.0[v] = y;
                    }
                }
            }
        }
    }
}

// ---- Square and H losses ----

/// All neighbor columns have the corresponding H bit.
fn supports(g: &Graph, z: Slice, i: I) -> bool {
    z.tests(g).iter().all(|t| {
        let j = g.map[t.map as I].fwd[i];
        j != u32::MAX && g.col[t.col as I].here.get(j as I)
    })
}

// Square death reason (if any).
impl Scene {
    fn check(&self, g: &Graph) -> Option<Death> {
        for &(y, b) in &self.bars {
            if y == u32::MAX || g.col[y as I].x == I::MAX {
                return Some(Death::Ray(b as I));
            }
        }
        for (u, &p) in self.pivot.iter().enumerate() {
            if let Some((y, z)) = p {
                let c = &g.col[y as I];
                if !g.cold
                    && c.lost.is_empty()
                    && z.tests(g).iter().all(|t| g.col[t.col as I].lost.is_empty())
                {
                    continue; // unchanged corner since previous vote
                }
                if !c.here.iter().any(|i| supports(g, z, i)) {
                    return Some(Death::Empty(u));
                }
            }
        }
        None
    }
}

/// None: column had no vote or already dead. Otherwise list of lost bits.
type Bans = Option<Vec<u32>>;

#[derive(Default)]
struct Scratch {
    active: Vec<Slice>,
    dirty: Bits,
}

impl Column {
    fn ban(&self, g: &Graph, live: &[bool], s: &mut Scratch) -> Bans {
        if self.x == I::MAX {
            return None;
        }
        s.active.clear();
        let mut scan = g.cold;
        for &(k, z) in &self.at {
            if live[k as I] {
                if z.empty() {
                    return Some(vec![]);
                }
                s.active.push(z);
            } else if g.prev[k as I] {
                scan = true; // lost square
            }
        }
        if s.active.is_empty() {
            return None;
        }

        let try_rows = if scan {
            &self.here
        } else {
            // Candidate rows: mapped back from a lost neighbor bit.
            s.dirty.0.clear();
            for z in &s.active {
                for t in z.tests(g) {
                    let lost = &g.col[t.col as I].lost;
                    if !lost.is_empty() {
                        s.dirty.0.resize(self.here.0.len(), 0);
                        let back = &g.map[t.map as I].bwd;
                        for &j in lost {
                            let i = back[j as I];
                            if i != u32::MAX {
                                s.dirty.add(i as I);
                            }
                        }
                    }
                }
            }
            s.dirty.cut(&self.here);
            &s.dirty
        };
        let mut banned = vec![];
        for i in try_rows.iter() {
            if !s.active.iter().any(|&z| supports(g, z, i)) {
                banned.push(small(i));
            }
        }
        Some(banned)
    }
}

// ---- Apply losses and log ----

impl Graph {
    fn apply(&self, l: &mut LaneX, bans: &[Bans]) -> Losses {
        let mut out = Losses::default();
        for r in 0..2 {
            let side = &self.side[2 * l.id + r];
            let mut log = vec![vec![]; l.half[r].len()];
            let mut root = vec![];
            for y in side.lo..side.lo + side.len {
                let c = &self.col[y];
                if c.x == I::MAX {
                    continue;
                }
                if let Some(lost) = &bans[y] {
                    for &i in lost {
                        let row = side.now[i as I];
                        l.half[r][row].1.del(c.x);
                        log[row].push(small(c.ray));
                    }
                } else {
                    root.push(c.x);
                    if r == 0 {
                        out.root.push(small(c.ray));
                    }
                }
            }
            for ((p, mask), bits) in l.half[r].iter_mut().zip(log) {
                for &x in &root {
                    mask.del(x);
                }
                if !bits.is_empty() {
                    out.half[r].push((encode(*p), bits));
                }
            }
        }
        out
    }

    fn read(&mut self, n: &Net) {
        let mut jobs = vec![];
        let mut rest = self.col.as_mut_slice();
        for (i, side) in self.side.iter_mut().enumerate() {
            let (cols, r) = rest.split_at_mut(side.len);
            rest = r;
            jobs.push((i, side, cols));
        }
        jobs.sort_by_key(|(_, s, _)| std::cmp::Reverse(s.len * s.now.len()));
        par(
            &mut jobs,
            || (),
            |_, _, (i, side, cols)| {
                side.read(cols, &n.ls[*i / 2], *i % 2);
            },
        );
    }

    fn vote(&mut self, file: &mut SquareData, n: &mut Net, clock: &mut Clock) {
        assert_eq!(self.epoch, n.nodes.epoch);
        let mut deaths = Deaths { stamp: clock.tick(), epoch: self.epoch, ..Deaths::default() };
        clock.reserve(60);
        let end = clock.tick();

        self.read(n);

        let sq = std::mem::take(&mut n.sq);
        let mut jobs: Vec<_> = sq.chunks(256).collect();
        let results = par(
            &mut jobs,
            || (),
            |_, _, chunk| chunk.iter().map(|&i| self.scene[i].check(self)).collect::<Vec<_>>(),
        );
        let mut live = vec![false; self.scene.len()];
        for (i, r) in sq.into_iter().zip(results.into_iter().flatten()) {
            if let Some(why) = r {
                deaths.add(i, why);
            } else {
                n.sq.push(i);
                live[i] = true;
            }
        }

        let mut bans = vec![None; self.col.len()];
        let mut jobs: Vec<_> = self.col.chunks(128).zip(bans.chunks_mut(128)).collect();
        par(&mut jobs, Scratch::default, |s, _, (cols, out)| {
            for (c, o) in cols.iter().zip(out.iter_mut()) {
                *o = c.ban(self, &live, s);
            }
        });

        let lanes = par(&mut n.ls, || (), |_, _, l| self.apply(l, &bans));
        file.squares.hist.votes.push(Voting { deaths, end, lanes });
        self.prev = live;
        self.cold = false;
    }
}
