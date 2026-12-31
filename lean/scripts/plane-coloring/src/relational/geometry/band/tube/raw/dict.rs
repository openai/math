//! Rectangle dictionary for a compact certificate pass (untrusted).

use super::*;

const INF: Stamp = (1 << RANK_W) - 1;

/// The spec of a directed incidence: selects the spine, gap and
/// transport to *endpoint* and *middle* of the diagonal decomposition.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct Spec {
    pub sp: I,
    pub gap: I,
    /// side of endpoint in lane
    pub r: I,
    pub g: [G; 2], // as in bar incidence
}

/// Sparse map pipe -> expiry stamp (exclusive). Missing = 0.
/// Sorted by pipe code.
type WSet = Vec<(I, Stamp)>;

#[derive(Default)]
pub(super) struct Sets {
    pub sets: Vec<WSet>,
    ids: HashMap<WSet, I>,
    pub meets: BTreeMap<[I; 2], I>,
    pub max: Vec<Stamp>,
}

impl Sets {
    fn add(&mut self, s: &WSet) -> I {
        if let Some(&i) = self.ids.get(s) {
            return i;
        }
        let i = self.sets.len();
        self.ids.insert(s.clone(), i);
        self.sets.push(s.clone());
        self.max.push(s.iter().map(|x| x.1).max().unwrap_or(0));
        i
    }

    /// Pointwise minimum. Memoize binary meets to amortize proof costs.
    fn meet(&mut self, [a, b]: [I; 2]) -> I {
        if a == b {
            return a;
        }
        let key = [a.min(b), a.max(b)];
        if let Some(&r) = self.meets.get(&key) {
            return r;
        }
        let mut v = vec![];
        let mut t = self.sets[b].iter().copied().peekable();
        for &(p, w) in &self.sets[a] {
            while t.next_if(|&(q, _)| q < p).is_some() {}
            if let Some((_, z)) = t.next_if(|&(q, _)| q == p) {
                v.push((p, w.min(z)));
            }
        }
        let r = self.add(&v);
        self.meets.insert(key, r);
        r
    }

    fn fold(&mut self, sets: impl Iterator<Item = I>) -> I {
        sets.reduce(|a, b| self.meet([a, b])).unwrap()
    }
}

/// Lane ray in the pool (survives through lane's first demand).
#[derive(Clone, Copy)]
pub(super) struct Row {
    pub ray: Ray,
    pub end: Stamp,
}

pub(super) struct Graph {
    pub spec: Spec,
    /// Map endpoint pipe -> weighted set of middles
    pub near: BTreeMap<I, I>,
    /// Weighted set of endpoints (entries weighted by max)
    pub dom: I,
}

/// A slot invokes one bar rule. Pad each bar's slot list at the
/// *front* by repeating its first; thus left-fold meets unaffected.
#[derive(Clone, Copy)]
pub(super) struct Slot {
    pub bar: I,
    pub graph: I,
}

pub(super) struct Leg {
    /// Endpoint corners indexed by e; here slots by opposite middle j
    pub slots: [Vec<Slot>; 2],
    pub dom: I, // meet of incident graph domains
}

pub(super) struct Context {
    pub sq: I,
    pub start: Stamp,
    pub zone: I, // Lean Zone
    pub diag: I,
    pub legs: [Leg; 2],
}

pub(super) struct Rect {
    pub ctx: I,
    pub end: [I; 2], // endpoint pipes
    pub mid: [I; 2], // middle sets
}

/// Compact raw shot rectangles. Ordered for rank lookup.
#[derive(Default)]
pub(super) struct Dict {
    /// demanded sites
    pub used: Vec<bool>,
    /// first demand per lane (or INF)
    pub first: Vec<Stamp>,
    /// pool by(spine,gap)
    pub pool: BTreeMap<(I, I), Vec<Row>>,
    pub sets: Sets,
    pub graphs: Vec<Graph>,
    pub ctxs: Vec<Context>, // by (square,zone)
    pub rects: Vec<Rect>,   // by (context,end)
}

// Temporary graph before interning
type Temp = BTreeMap<I, WSet>;
type TempLeg = [Vec<(Spec, I)>; 2];

fn transform(s: Spec, y: Ray) -> [I; 2] {
    from_fn(|j| {
        let r = s.r ^ j;
        let t = book().sp[s.sp][r].t;
        keys::q(t, s.g[r].inv().p(t, y.q[r]))
    })
}

impl Dict {
    /// Build lane pool and return earliest demand per square.
    fn start(&mut self, sites: &[Site]) -> BTreeMap<I, Stamp> {
        let mut start = BTreeMap::new();
        let mut lanes = vec_n(book().sp.len(), |_| BTreeMap::new());
        for s in sites.iter().filter(|s| self.used[s.id]) {
            let snap = &s.phase.snap;
            start.entry(s.job.data.sq).or_insert(snap.open);
            for a in s.job.data.arcs() {
                lanes[a.id].insert(snap.open, &snap.lanes[&a.id]);
            }
        }

        for (sp, hist) in lanes.iter().enumerate() {
            let Some((&first, base)) = hist.first_key_value() else {
                self.first.push(INF);
                continue;
            };
            self.first.push(first);
            for (&y, &id) in base.rays.iter().zip(&base.ids) {
                let end = hist
                    .iter()
                    .find(|(_, l)| l.ids.binary_search(&id).is_err())
                    .map_or(INF, |(&t, _)| t);
                self.pool.entry((sp, y.d)).or_default().push(Row { ray: y, end });
            }
        }
        start
    }

    fn graph(&self, s: Spec) -> Temp {
        let mut g = Temp::new();
        for row in self.pool.get(&(s.sp, s.gap)).into_iter().flatten() {
            let [a, b] = transform(s, row.ray);
            g.entry(a).or_default().push((b, row.end));
        }
        for v in g.values_mut() {
            v.sort_unstable();
            assert!(v.windows(2).all(|x| x[0].0 < x[1].0));
        }
        g
    }

    /// Pick diagonal minimizing endpoint product. Drop duplicate
    /// orientations of a bar if giving the exact same constraint.
    fn geometry(
        &self,
        cache: &mut BTreeMap<Spec, Temp>,
        sq: I,
        start: Stamp,
        z: Zone,
    ) -> (I, [TempLeg; 2]) {
        (0..2)
            .map(|d| {
                let legs: [TempLeg; 2] = from_fn(|e| {
                    from_fn(|j| {
                        let u = d ^ (3 * e);
                        let v = d ^ 1 ^ (3 * j);
                        let axis = (u ^ v) - 1;
                        let mut pairs = vec![];
                        for a in square::solve::incidences(sq) {
                            let r = (a.u[0] != u) as I;
                            if a.u[r] != u || a.u[r ^ 1] != v {
                                continue;
                            }
                            let gap = a.g[0].gap(square::square(sq).axis(a.u[0], axis).gap(z));
                            let s = Spec { sp: a.id, gap, r, g: a.g };
                            cache.entry(s).or_insert_with(|| self.graph(s));
                            pairs.push((s, a.bar[0]));
                        }
                        assert!(!pairs.is_empty());
                        pairs.sort_unstable();
                        let mut out = vec![];
                        for (s, b) in pairs {
                            if out.iter().all(|(t, _)| cache[t] != cache[&s]) {
                                out.push((s, b));
                            }
                        }
                        out
                    })
                });
                let n = legs.each_ref().map(|leg| {
                    cache[&leg[0][0].0]
                        .keys()
                        .filter(|&x| {
                            leg.iter().flatten().all(|(s, _)| {
                                cache[s].get(x).is_some_and(|v| v.iter().any(|&(_, w)| w > start))
                            })
                        })
                        .count()
                });
                (n[0] * n[1], d, legs)
            })
            .min_by_key(|(k, _, _)| *k)
            .map(|(_, d, l)| (d, l))
            .unwrap()
    }

    fn geometry_all(&mut self, squares: BTreeMap<I, Stamp>) {
        let mut cache = BTreeMap::new();
        let mut used = BTreeMap::new();
        for (sq, start) in squares {
            let s = square::square(sq);
            for z in (0..6 * s.layers()).map(zone) {
                let (diag, legs) = self.geometry(&mut cache, sq, start, z);
                let legs = legs.map(|l| {
                    let slots: [Vec<_>; 2] = l.map(|v| {
                        v.into_iter()
                            .map(|(spec, bar)| {
                                let graph = *used
                                    .entry(spec)
                                    .or_insert_with(|| self.add(spec, &cache[&spec]));
                                Slot { bar, graph }
                            })
                            .collect()
                    });
                    let ends = slots
                        .each_ref()
                        .map(|v| self.sets.fold(v.iter().map(|s| self.graphs[s.graph].dom)));
                    Leg { slots, dom: self.sets.meet(ends) }
                });
                self.ctxs.push(Context { sq, start, zone: zone_code(s, z), diag, legs });
            }
        }
        self.ctxs.sort_by_key(|c| (c.sq, c.zone));
    }

    fn add(&mut self, spec: Spec, g: &Temp) -> I {
        let i = self.graphs.len();
        let near: BTreeMap<_, _> = g.iter().map(|(&q, s)| (q, self.sets.add(s))).collect();
        let dom = near.iter().map(|(&q, &s)| (q, self.sets.max[s])).collect();
        self.graphs.push(Graph { spec, near, dom: self.sets.add(&dom) });
        i
    }

    pub fn slots(&self) -> I {
        self.ctxs
            .iter()
            .flat_map(|c| &c.legs)
            .flat_map(|l| &l.slots)
            .map(Vec::len)
            .max()
            .unwrap_or(1)
    }

    fn rectangles(&mut self) {
        for (ctx, c) in self.ctxs.iter().enumerate() {
            let [aa, bb] = c.legs.each_ref().map(|l| {
                let mut out = vec![];
                for (q, d) in self.sets.sets[l.dom].clone() {
                    if d <= c.start {
                        continue;
                    }
                    let paths = l
                        .slots
                        .each_ref()
                        .map(|v| self.sets.fold(v.iter().map(|s| self.graphs[s.graph].near[&q])));
                    out.push((q, paths));
                }
                out
            });
            for (x, a) in aa {
                for &(y, b) in &bb {
                    let mid = from_fn(|i| self.sets.meet([a[i], b[i]]));
                    if mid.iter().all(|&s| self.sets.max[s] > c.start) {
                        self.rects.push(Rect { ctx, end: [x, y], mid });
                    }
                }
            }
        }
    }

    pub fn build(sites: &[Site], used: Vec<bool>) -> Self {
        let mut d = Dict { used, ..Dict::default() };
        let start = d.start(sites);
        d.geometry_all(start);
        d.rectangles();
        d
    }
}
