//! Local dispatch replay, at a single job.
//!
//! Seeds are failures of singles or adjacent pairs, or else similar
//! requests to exclude votes. Split on an adjacent corner via square
//! pair lists. To control branching, use a diagonal as a separator;
//! before splitting on the last corner try dropping the corner on
//! the other side (`quick`). After each split derive only the core
//! exclusion, omitting fixed data unused by any child. This improves
//! reuse across seeds. Preferences over immediate blockers are also
//! sharing heuristics.
//!
//! Search depth at most three splits (twice, if we jump to a failure
//! without the vote). As a fallback at full assignments, issue any
//! remaining request to `inner`. This relies on solver correctness:
//! a full beam surviving there and supporting the vote should have been
//! counted by the solver, contradicting the seed. Ultimately all
//! exclusions used must have Lean proofs.
//!
//! Even under mode d, the diagonal heuristic should avoid the cartesian
//! product of the sides: `quick` will succeed. Once we fixed the separator
//! and one other corner and they pass the direct checks, this side is a
//! surviving path that would support the vote. No value on the other side
//! does the same, hence all are blocked by direct checks.

use super::*;
use inner::Query;

// Penalize an inner ban that uses a vote versus one reusable across votes.
const VOTE_COST: I = 40;

/// Directed conditional pair lists, matching the square whitelist.
/// Only adjacent indices used.
struct Index {
    dom: [HashMap<I, I>; 4],
    next: [[Vec<Vec<I>>; 4]; 4],
    arc: HashMap<I, I>,
}

impl Index {
    fn new(d: &Data) -> Self {
        let dom = from_fn(|u| d.dom[u].iter().enumerate().map(|(a, &p)| (port(p), a)).collect());
        let arc = d.arcs().iter().enumerate().map(|(h, e)| (e.bar[0], h)).collect();
        let mut next: [[Vec<Vec<I>>; 4]; 4] = Default::default();

        for (i, bars) in d.bars().iter().enumerate() {
            let [u, v] = ends(i);
            next[u][v] = vec![vec![]; d.dom[u].len()];
            next[v][u] = vec![vec![]; d.dom[v].len()];
            // Intersection over mandatory orientations
            let pairs = |h: I| d.rows[h].j.iter().map(|(p, _)| *p);
            let mut a: Vec<_> = pairs(bars[0]).collect();
            a.sort_unstable();
            for &b in &bars[1..] {
                let mut x: Vec<_> = pairs(b).collect();
                x.sort_unstable();
                a.retain(|p| x.binary_search(p).is_ok());
            }
            for [p, q] in a.into_iter().map(|a| a.map(|p| p as I)) {
                next[u][v][p].push(q);
                next[v][u][q].push(p);
            }
        }
        Index { dom, next, arc }
    }
}

/// Replay result. A split of a request tries fixing corner v
/// along the constraint from already fixed u.
#[derive(Default)]
pub(super) struct Replay {
    /// Request → (height,u,v,new trials)
    pub splits: BTreeMap<Request, (I, I, I, I)>,
    pub one: Vec<(Request, I)>,
    pub two: Vec<(Request, I)>, // request and cyclic bar idx
    pub ask: BTreeSet<Query>,
}

pub(super) fn replay(t: Site, seeds: &[Request]) -> Replay {
    let mut out = Replay::default();
    let idx = Index::new(&t.job.data);
    let mut work = vec![];
    for &r in seeds {
        assert!(r.epoch == t.phase.snap.epoch && r.sq == t.job.data.sq);
        if let Some(u) = (0..4).find(|&u| r.ports[u].is_some_and(|a| !idx.dom[u].contains_key(&a)))
        {
            out.one.push((r, u));
            continue;
        }
        let base = from_fn(|u| r.ports[u].map(|a| idx.dom[u][&a]));
        let vote = r.vote.map(|(bar, y)| {
            let h = idx.arc[&bar];
            let lane = &t.phase.snap.lanes[&t.job.data.arcs()[h].id];
            (h, lane.ids.binary_search(&y).unwrap())
        });
        work.push(Query { base, vote });
    }
    if work.is_empty() {
        return out;
    }

    let mut d = Dfs::new(t, idx);
    d.dead = work.iter().filter(|q| q.vote.is_none()).map(|q| q.base).collect();
    let seeds = work.into_iter().map(|q| d.search(q)).collect();
    d.emit(seeds, &mut out);
    out
}

type Base = [Option<I>; 4];
fn pair(base: &Base, i: I) -> Option<[I; 2]> {
    let [u, v] = ends(i);
    Some([base[u]?, base[v]?])
}
fn solo(u: I, p: I) -> Base {
    let mut base = [None; 4];
    base[u] = Some(p);
    base
}
fn duo(i: I, [p, r]: [I; 2]) -> Base {
    let [u, v] = ends(i);
    let mut base = solo(u, p);
    base[v] = Some(r);
    base
}

struct Dfs<'a> {
    idx: Index,
    job: &'a Job,
    g: Grid<'a>,
    /// Rays hit by an incidence: reverse shot map
    rev: Vec<HashMap<I, Vec<u32>>>,
    /// Known-impossible prescriptions, also needed as seeds
    dead: BTreeSet<Base>,
    memo: HashMap<Query, I>,
    arena: Vec<Derivation>,
    mask: Bits,
    weak: HashMap<Base, Option<I>>,
    order: [I; 16],
    sep: [I; 2],
    side: [I; 2],
    quick: HashMap<(Query, I), Option<I>>,
}

impl<'a> Dfs<'a> {
    fn new(t: Site<'a>, idx: Index) -> Self {
        let g = t.grid();
        let rev =
            g.w.via
                .iter()
                .map(|xs| {
                    let mut rev = HashMap::<I, Vec<u32>>::new();
                    for (j, &y) in xs.iter().enumerate() {
                        rev.entry(y as I).or_default().push(small(j));
                    }
                    rev
                })
                .collect();
        let dead = BTreeSet::new();
        let mask = Bits::new(g.w.xs.len());
        let mut order = from_fn(|m| m);
        order.sort_by_key(|m| {
            (0..4).filter(|u| *m >> u & 1 != 0).map(|u| g.d.dom[u].len() + 8).sum::<I>()
        });
        let i = beams::Paths::new(&g).split();
        let sep = [C[i], C[i ^ 2]];
        let side = [C[i ^ 1], C[i ^ 3]];
        let quick = HashMap::new();
        Self {
            idx,
            job: t.job,
            g,
            rev,
            dead,
            memo: HashMap::new(),
            arena: vec![],
            mask,
            weak: HashMap::new(),
            order,
            sep,
            side,
            quick,
        }
    }

    fn request(&self, q: Query) -> Request {
        let ports = from_fn(|u| q.base[u].map(|p| port(self.g.d.dom[u][p])));
        let vote = q.vote.map(|(h, y)| {
            let a = self.g.d.arcs()[h];
            (a.bar[0], self.g.s.lanes[&a.id].ids[y])
        });
        Request { epoch: self.g.s.epoch, sq: self.g.d.sq, ports, vote }
    }

    /// Emit splits and dependencies of the seed derivations.
    fn emit(&self, seeds: Vec<I>, out: &mut Replay) {
        let mut used = vec![false; self.arena.len()];
        for i in seeds {
            used[i] = true;
        }
        for (i, d) in self.arena.iter().enumerate().rev() {
            if !used[i] {
                continue;
            }
            match &d.why {
                Why::Two(e) => out.two.push((self.request(d.core), *e)),
                Why::Ask => {
                    out.ask.insert(d.core);
                }
                Why::Split(u, v, js) => {
                    for &j in js {
                        used[j] = true;
                    }
                    let row = (d.height, *u, *v, js.len());
                    let t = out.splits.entry(self.request(d.core)).or_insert(row);
                    if row < *t {
                        *t = row;
                    }
                }
            }
        }
    }
}

struct Derivation {
    core: Query,
    height: I,
    why: Why,
}

enum Why {
    Two(I),
    Ask,
    Split(I, I, Vec<I>),
}

fn always(base: Base) -> Query {
    Query { base, vote: None }
}
fn count(b: Base) -> I {
    b.into_iter().flatten().count()
}

impl Dfs<'_> {
    fn wt(&self, b: Base) -> I {
        (0..4).filter(|u| b[*u].is_some()).map(|u| self.g.d.dom[u].len() + 8).sum()
    }

    fn conclude(&mut self, core: Query, height: I, why: Why) -> I {
        let i = self.arena.len();
        self.arena.push(Derivation { core, height, why });
        i
    }

    /// A small direct blocker independent of vote.
    fn weak(&mut self, b: Base) -> Option<I> {
        if let Some(&w) = self.weak.get(&b) {
            return w;
        }
        let w = self.direct(b);
        self.weak.insert(b, w);
        w
    }

    fn direct(&mut self, b: Base) -> Option<I> {
        // Prioritize pair list deficits.
        for e in 0..4 {
            let Some(ps @ [p, r]) = pair(&b, e) else {
                continue;
            };
            let [u, v] = ends(e);
            if self.idx.next[u][v][p].binary_search(&r).is_err() {
                let t = duo(e, ps);
                if b != t {
                    return self.weak(t);
                }
                return Some(self.conclude(always(t), 0, Why::Two(e)));
            }
        }
        // Ensure any failed solo takes precedence.
        for u in 0..4 {
            if let Some(p) = b[u] {
                let t = solo(u, p);
                if b != t && self.g.corner[u][p].fail.is_some() {
                    return self.weak(t);
                }
            }
        }

        // Try dropping an endpoint. Prefer a smaller blocker if found.
        let mut best = None;
        let mut n = I::MAX;
        for u in 0..4 {
            let mut t = b;
            if t[u].take().is_none() {
                continue;
            }
            if let Some(i) = self.weak(t) {
                let k = self.wt(self.arena[i].core.base);
                if k < n {
                    n = k;
                    best = Some(i);
                }
            }
        }
        if best.is_some() {
            return best;
        }
        self.g.partial(&b, &mut self.mask)?;
        Some(self.conclude(always(b), 0, Why::Ask))
    }

    /// Vote unsupported (needs duo masks for adjacent assignments)
    fn missing(&self, q: Query) -> bool {
        let Some((h, y)) = q.vote else {
            return false;
        };
        let Some(xs) = self.rev[h].get(&y) else {
            return true;
        };
        let ms = self.g.masks(&q.base);
        xs.iter().all(|&x| ms.iter().flatten().any(|m| !m.get(x as I)))
    }

    fn miss_core(&self, q: Query) -> Query {
        let m: I = (0..4).map(|u| (q.base[u].is_some() as I) << u).sum();
        for k in self.order {
            if k == m {
                return q;
            }
            if k & !m != 0 {
                continue;
            }
            let base = from_fn(|u| if k >> u & 1 != 0 { q.base[u] } else { None });
            let r = Query { base, ..q };
            if self.missing(r) {
                return r;
            }
        }
        unreachable!()
    }

    /// Drop vote entirely if we already need the simpler ban.
    fn jump(&self, q: Query) -> Option<Base> {
        q.vote?;
        let xs = (0..4).filter_map(|u| Some(solo(u, q.base[u]?)));
        let ys = (0..4).filter_map(|e| Some(duo(e, pair(&q.base, e)?)));
        xs.chain(ys).filter(|b| self.dead.contains(b)).min_by_key(|b| self.wt(*b))
    }
}

fn set(mut q: Query, v: I, p: I) -> Query {
    q.base[v] = Some(p);
    q
}

impl Dfs<'_> {
    fn direct_vote(&mut self, q: Query) -> Option<I> {
        let weak = self.weak(q.base);
        if q.vote.is_none() {
            return weak;
        }

        let mut cost = I::MAX;
        if let Some(i) = weak {
            let d = &self.arena[i];
            if count(d.core.base) <= 1 || matches!(d.why, Why::Two(_)) {
                return weak;
            }
            cost = self.wt(d.core.base);
        }
        let jump = self.jump(q).filter(|b| self.wt(*b) < cost);
        if let Some(b) = jump {
            cost = self.wt(b);
        }
        if VOTE_COST < cost && self.missing(q) {
            let core = self.miss_core(q);
            if self.wt(core.base) + VOTE_COST < cost {
                return Some(self.conclude(core, 0, Why::Ask));
            }
        }
        if let Some(b) = jump {
            return Some(self.search(always(b)));
        }
        weak
    }

    fn trial(&self, q: Query, v: I) -> (I, I, I) {
        [v ^ 1, v ^ 2]
            .into_iter()
            .filter_map(|u| Some((self.idx.next[u][v][q.base[u]?].len(), u, v)))
            .min()
            .unwrap()
    }

    /// Split by adding v; project out fixed fields not needed for
    /// any child contradiction.
    fn split(&mut self, q: Query, v: I, shallow: bool) -> Option<I> {
        let (_, u, _) = self.trial(q, v);
        let p = q.base[u].unwrap();
        let mut core = always(solo(u, p));
        let mut height = 1;
        let mut js = vec![];
        for r in self.idx.next[u][v][p].clone() {
            let c = set(q, v, r);
            let j = if shallow { self.direct_vote(c)? } else { self.search(c) };
            let d = &self.arena[j];

            // Child core mentioned no data outside the parent?
            if d.core.base[v].is_none() {
                return Some(j);
            }

            js.push(j);
            height = height.max(d.height + 1);
            // Parent requires this data minus the field split on
            for w in 0..4 {
                if w != v && d.core.base[w].is_some() {
                    core.base[w] = q.base[w];
                }
            }
            if d.core.vote.is_some() {
                core.vote = q.vote;
            }
        }
        Some(self.conclude(core, height, Why::Split(u, v, js)))
    }

    /// Can we refute a fixed separator projection by checking just one side?
    fn quick(&mut self, q: Query, v: I) -> Option<I> {
        if let Some(&x) = self.quick.get(&(q, v)) {
            return x;
        }
        let x = self.split(q, v, true);
        self.quick.insert((q, v), x);
        x
    }

    /// Given an impossible query, refute it or a subquery.
    fn search(&mut self, q: Query) -> I {
        // Preserve one-side cores when possible
        if count(q.base) == 4 {
            for a in self.side {
                let mut t = q;
                t.base[a] = None;
                if let Some(i) = self.direct_vote(t) {
                    return i;
                }
            }
        }
        if let Some(i) = self.direct_vote(q) {
            return i;
        }
        if let Some(&i) = self.memo.get(&q) {
            return i;
        }
        let i = self.deeper(q);
        self.memo.insert(q, i);
        i
    }

    fn deeper(&mut self, q: Query) -> I {
        if !self.job.full {
            // Pair-only job: any lost corner has a bar without a
            // passing duo, so can be resolved immediately.
            assert_eq!(count(q.base), 1);
            let u = q.base.iter().position(Option::is_some).unwrap();
            return [u ^ 1, u ^ 2].into_iter().find_map(|v| self.split(q, v, true)).unwrap();
        }
        if count(q.base) == 4 {
            // Either the beam failed or the final vote doesn't see
            // the requested ray.
            return self.conclude(q, 0, Why::Ask);
        }

        // Complete separator before putting the two sides together.
        let v = if self.sep.iter().all(|u| q.base[*u].is_some()) {
            let v = self.side.into_iter().find(|v| q.base[*v].is_none()).unwrap();
            let mut s = q;
            for a in self.side {
                s.base[a] = None;
            }
            if q.vote.is_some() {
                if let Some(i) = self.quick(always(s.base), v) {
                    return i;
                }
            }
            if let Some(i) = self.quick(s, v) {
                return i;
            }
            v
        } else {
            let targets =
                if self.side.iter().any(|a| q.base[*a].is_some()) { self.sep } else { self.side };
            targets
                .into_iter()
                .filter(|v| q.base[*v].is_none())
                .map(|v| self.trial(q, v))
                .min()
                .unwrap()
                .2
        };
        self.split(q, v, false).unwrap()
    }
}
