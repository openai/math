//! Propagate node constraints, expand lanes after splitting.

use super::*;

/// Ask for an edge at a particular orientation of an active pivot.
/// The port transform g takes the side to the node frame.
pub(super) fn ori(t: I) -> &'static [(I, (I, G))] {
    static CACHE: OnceLock<[Vec<(I, (I, G))>; 4]> = OnceLock::new();
    &CACHE.get_or_init(|| {
        let mut a = from_fn(|t| vec![(0, (0, ID)); ty(t).p.len()]);
        for (id, sp) in book().sp.iter().enumerate() {
            for (r, z) in sp.iter().enumerate() {
                for &g in &ty(z.t).sym {
                    a[z.t][g.p(z.t, z.p)] = (id, (r, g));
                }
            }
        }
        a
    })[t]
}

type Row<'a> = (&'a LaneX, I, G, Option<&'a Bits>);

#[derive(Default)]
struct Play {
    // Last count of edge choices feeding projections for each pivot.
    rays: Vec<I>,
}

/// Projection from edges. For every surviving dyad around an active
/// pivot, the requested orientation needs to contribute a ray.
/// Row list pre-selected for this node id. After a call to play_pair it
/// is sufficient to check again pivots whose source rows have shrunk;
/// Loss of dyads alone does not require a re-check.
fn play_pair(t: I, sym: &[G], a: &mut Dyads, rows: &[Row], prev: &mut Play) -> Vec<(u16, u16, u8)> {
    let orientation = ori(t);
    let mut counts = vec![0; ty(t).p.len()];
    let mut sources = vec![];
    for &row @ (lane, r, g0, bits) in rows {
        let n = bits.map_or(lane.rays.len(), Bits::count);
        for &k in sym {
            let g = k.mul(g0);
            let p = g.p(t, lane.sp()[r].p);
            if orientation[p].1 != (r, g) || a.ord[p] == 0 {
                continue;
            }
            counts[p] += n;
            sources.push((p, g, row));
        }
    }

    let old = std::mem::replace(&mut prev.rays, counts);
    // Collect projections for possibly affected pivots (others omitted).
    let mut yes = vec![vec![]; ty(t).p.len()];
    for &p in &a.ps {
        if pipe(t, p).on() && old.get(p) != Some(&prev.rays[p]) {
            yes[p].resize(a.ps.len() + 1, 0u16);
        }
    }
    for (p, g, (lane, r, _, bits)) in sources {
        let out = &mut yes[p];
        if out.is_empty() {
            continue;
        }
        let perm = &ty(t).perm[g.0];
        let mut hit = |x: Ray| {
            let q = perm[x.q[r]];
            out[a.ord[q]] |= 1 << g.gap(x.gap(r));
        };
        if let Some(row) = bits {
            for i in row.iter() {
                hit(lane.rays[i]);
            }
        } else {
            for &x in &lane.rays {
                hit(x);
            }
        }
    }

    // Emit symbol losses, then remaining pair losses modulo symmetry.
    let mut no = vec![];
    let mut ok = vec![true; ty(t).p.len()];
    for &p in &a.ps {
        if !yes[p].is_empty() && yes[p][a.ord[p]] & 1 == 0 {
            ok[p] = false;
            no.push((short(p), short(p), 0));
            let i = a.at(p, p);
            a.mat[i] = 0;
        }
    }
    let dirty = !no.is_empty();
    for &p in &a.ps {
        if !ok[p] || yes[p].is_empty() {
            continue;
        }
        for &q in &a.ps {
            if !ok[q] {
                continue;
            }
            let i = a.at(p, q);
            for d in bits((a.mat[i] & !yes[p][a.ord[q]]) as u64) {
                if a.mat[i] >> d & 1 == 0 {
                    continue;
                }
                let j = a.at(q, p);
                no.push((short(p), short(q), d as u8));
                a.mat[i] ^= 1 << d;
                a.mat[j] &= !(1 << neg(d));
            }
        }
    }
    if dirty {
        a.clean(t);
    }
    no
}

/// Assumes solver sat cache invariants: unchanged epoch, monotone
/// losses of H, J and R. Cold reset required if rejoining.
#[derive(Default)]
pub(super) struct Cache {
    roots: [Play; 4],
    nodes: Vec<Play>,
    heard: Vec<Presence>,
    lanes: Vec<Rows>,
}

/// Summary to detect changes relevant to each pivot at a node.
/// Dyad entries are monotone decreasing (work with labels so that a
/// change of ord is invisible). Markers can change; compare mark lists
/// explicitly, which determines v.dot. Always hear absent pivots.
#[derive(Default)]
struct Presence {
    mass: Vec<I>,
    marks: Vec<I>,
    steady: Mask,
}

impl Presence {
    fn observe(&mut self, v: &VVert) {
        self.steady = Mask::default();
        if v.live() {
            self.mass.resize(v.dot.len(), 0);
            let same = self.marks == v.marks;
            let n = v.a.ps.len() + 1;
            for &p in &v.a.ps {
                let row = n * v.a.ord[p];
                let w = v.a.mat[row..row + n].iter().map(|&x| x as I).sum();
                if same && self.mass[p] == w {
                    self.steady.add(p);
                }
                self.mass[p] = w;
            }
            self.marks.clone_from(&v.marks);
        }
    }
}

/// Also cache input row counts to skip rescanning steady rows.
/// Reordering may cause extra rescans.
#[derive(Default)]
struct Rows {
    half: [Vec<(Port, I)>; 2],
    both: Vec<([Port; 2], I)>,
}

fn hearing<T: Eq + Copy>(
    rows: &mut Vec<(T, Bits)>,
    cache: &mut Vec<(T, I)>,
    steady: impl Fn(T) -> bool,
    mut update: impl FnMut(T, &mut Bits) -> bool,
) {
    let mut before = std::mem::take(cache).into_iter();
    cache.reserve(rows.len());
    rows.retain_mut(|(key, row)| {
        let n = row.count();
        let same = before.find(|&(old, _)| old == *key).is_some_and(|(_, m)| m == n);
        if !(same && steady(*key)) && !update(*key, row) {
            return false;
        }
        cache.push((*key, n));
        true
    });
}

impl Solver {
    pub(super) fn root_play(&mut self) {
        self.root_play_cached(&mut Cache::default());
    }

    pub(super) fn root_play_cached(&mut self, c: &mut Cache) {
        let s = self.clock.tick();
        for t in 0..4 {
            let mut rows = vec![];
            for l in &self.net.ls {
                for r in 0..2 {
                    if l.sp()[r].t == t {
                        rows.push((l, r, ID, None));
                    }
                }
            }
            let no = play_pair(t, &ty(t).sym, &mut self.roots[t], &rows, &mut c.roots[t]);
            if !no.is_empty() {
                self.log.play.push((small(t), small(s), no));
            }
        }
    }

    pub(super) fn play(&mut self) {
        self.play_cached(&mut Cache::default());
    }

    pub(super) fn play_cached(&mut self, c: &mut Cache) {
        let s = self.clock.tick();
        let vs = &mut self.net.nodes.vs;
        let mut rows = vec![vec![]; vs.len()];
        for l in &self.net.ls {
            for r in 0..2 {
                for (p, row) in &l.half[r] {
                    rows[p.i].push((l, r, p.g, Some(row)));
                }
            }
        }
        c.nodes.resize_with(vs.len(), Play::default);
        let mut jobs =
            vs.iter_mut().zip(&mut c.nodes).filter(|(v, _)| v.live()).collect::<Vec<_>>();
        let logs = par(
            &mut jobs,
            || (),
            |_, _, (v, m)| {
                let no = play_pair(v.t, &v.sym, &mut v.a, &rows[v.ctx], m);
                (!no.is_empty()).then(|| (small(v.ctx), small(s), no))
            },
        );
        self.log.play.extend(logs.into_iter().flatten());
    }

    pub(super) fn listen(&mut self) {
        self.net.nodes.press(catalog(), &mut self.clock);
        self.hear();
    }

    pub(super) fn hear(&mut self) {
        self.hear_cached(&mut Cache::default());
    }

    pub(super) fn hear_cached(&mut self, c: &mut Cache) {
        let vs = &self.net.nodes.vs;
        let s = self.clock.tick();
        c.heard.resize_with(vs.len(), Presence::default);
        for (p, v) in c.heard.iter_mut().zip(vs) {
            p.observe(v);
        }
        c.lanes.resize_with(self.net.ls.len(), Rows::default);
        let mut items: Vec<_> =
            self.net.ls.iter_mut().zip(&mut self.log.tape).zip(&mut c.lanes).collect();
        par(&mut items, || (), |_, _, ((l, t), rows)| hear(l, t, s, vs, &c.heard, rows));
        self.tidy();
    }

    pub(super) fn split(&mut self, types: &str) {
        let (types, code) = types.split_once('@').unwrap_or((types, "0"));
        // @N suffix enables reranking the top N split candidates
        // via lookahead probing on D entries with trivial symmetry.
        let top = code.parse().unwrap();
        let (types, sel) = match types.split_once('.') {
            None => (types, None),
            Some((t, s)) => (t, Some(select::select(&self.net, s))),
        };
        let ns = &mut self.net.nodes;
        let probe = (top > 1).then(|| angular::Probe::new(&self.net.ls, &ns.vs, &self.roots));
        let parent = ns.split(
            catalog(),
            &mut self.clock,
            top,
            |id, v| probe.as_ref().unwrap().cost(id, v),
            |v| {
                (v.t != D || sel.as_ref().map_or(true, |a| a[v.ctx]))
                    && types.as_bytes().contains(&b"dpts"[v.t])
            },
        );
        let cos = &mut self.net.cos;
        for v in &ns.vs[cos.len()..] {
            cos.push(Coset::new(v.t, &v.sym));
        }

        // Press before expanding rows to reduce work.
        ns.press(catalog(), &mut self.clock);
        let vs = &ns.vs;

        par(
            &mut self.net.ls,
            || (),
            |_, _, l| {
                assert!(l.join.is_none());
                for r in 0..2 {
                    let z = l.sp()[r];
                    let ix: HashMap<_, _> = l.half[r].drain(..).collect();
                    if ix.is_empty() {
                        continue;
                    }
                    for (i, v) in vs.iter().enumerate() {
                        if !v.live() || v.t != z.t {
                            continue;
                        }
                        for &g in &cos[i].gs {
                            let p = g.p(v.t, z.p);
                            if !v.a.get(p, 0, p) {
                                continue;
                            }
                            let j = parent[i];
                            if let Some(row) = ix.get(&Port { i: j, g: cos[j].norm(g) }) {
                                l.half[r].push((Port { i, g }, row.clone()));
                            }
                        }
                    }
                }
            },
        );
        self.frontier();
        self.hear();
    }
}

fn hear(l: &mut LaneX, t: &mut Tape, s: Stamp, vs: &[VVert], cache: &[Presence], rows: &mut Rows) {
    let sp = l.sp();
    let mut listen = |k: L, row: &mut Bits, r: I| {
        let p = k.p[r];
        let v = &vs[p.i];
        let q = p.pivot(sp[r]);
        // Port projection onto node context and pivot pipe.
        if !v.live() || !v.a.get(q, 0, q) {
            return false;
        }

        let mut dots = (1 << v.n) - 1;
        let mut gaps = 4095u32;
        let perm = &ty(v.t).perm[p.g.0];
        row.filter(|i| {
            let y = l.rays[i];
            let x = perm[y.q[r]];
            if !v.a.get(q, p.g.gap(y.gap(r)), x) {
                return false;
            }
            dots &= !v.dot[x];
            gaps &= !(1 << y.d);
            true
        });

        let need = if gaps != 0 {
            gaps.trailing_zeros()
        } else if dots != 0 {
            mark(r, v.marks[dots.trailing_zeros() as I])
        } else {
            return true;
        };
        t.drop.push((k.pack(), small(s), need));
        false
    };

    let steady = |r: I, p: Port| cache[p.i].steady.get(p.pivot(sp[r]));
    for r in 0..2 {
        hearing(
            &mut l.half[r],
            &mut rows.half[r],
            |p| steady(r, p),
            |p, row| listen(L::half(l.id, r, p), row, r),
        );
    }
    if let Some(j) = &mut l.join {
        hearing(
            &mut j.rows,
            &mut rows.both,
            |p| (0..2).all(|r| steady(r, p[r])),
            |p, row| {
                let k = L { sp: l.id, p, want: j.want.is_some() };
                (0..2).all(|r| listen(k, row, r))
            },
        );
    }
}

#[path = "select.rs"]
mod select;
