//! Angular jobs and archives.

use super::*;
mod fire;
mod probe;
mod seed;
use rows::{Data, Input, data, jobs};

impl Input<'_> {
    fn sweep<T>(&self, rounds: I, mode: u8, f: impl FnOnce(angle_support::Pin) -> T) -> T {
        let z: Vec<_> =
            self.ray.iter().map(|x| Zone { slot: x.slot(), layer: x.end() as I }).collect();
        let ends = from_fn::<_, 2, _>(|r| angle_support::End {
            t: book().sp[self.k.sp][r].t,
            p: &self.p[r],
            rev: self.k.p[r].g.rev(),
            track: if mode & 1 != 0 { self.data[r].tunes } else { None },
        });
        f(angle_support::Pin {
            joint: (mode & 2 != 0).then_some(self.ray.as_slice()),
            n: 2,
            z: &z,
            ends: &ends,
            rounds,
            marks: angle_support::Marks { all: self.all(), twice: self.twice, hit: &self.hit },
        })
    }
}

pub(super) struct Batch {
    stamp: Stamp,
    rounds: I,
    mode: u8,
    records: Vec<Record>,
    context: BTreeMap<I, Snapshot>,
    lane: Vec<Vec<I>>,
    size: I, // bans
}
impl Batch {
    /// Modes below 4: standard angular archive with snapshots and numbered jobs.
    /// Mode 4: joint_reachability (separate replay).
    fn archived(&self) -> &[Record] {
        if self.mode < 4 { &self.records } else { &[] }
    }
}

#[derive(Clone, Copy)]
pub(super) struct JointReachability<'a> {
    pub stamp: Stamp,
    pub k: L,
    pub input: &'a Bits,
    pub losses: &'a [u32],
    pub ids: &'a [I],
    pub data: [Data<'a>; 2],
}

pub(super) fn convoy_losses(f: &EdgeData) -> impl Iterator<Item = JointReachability<'_>> {
    f.pin.iter().filter(|b| b.mode == 4).flat_map(|b| {
        b.records.iter().map(move |r| {
            let k = L::unpack(r.k);
            JointReachability {
                stamp: b.stamp,
                k,
                input: &r.input,
                losses: r.losses.as_deref().unwrap(),
                ids: &b.lane[k.sp],
                data: k.p.map(|p| b.context[&p.i].as_data()),
            }
        })
    })
}

struct Record {
    k: u128,
    input: Bits,              // in lane indices
    losses: Option<Vec<u32>>, // sym (global ids), or Has absent
}

struct Snapshot {
    a: Dyads,
    tunes: Option<Vec<u32>>,
    dot: Vec<u32>,
    twice: u32,
    marks: Vec<I>,
}

dump_impl!(Batch, stamp, rounds, mode, records, context, lane, size);
dump_impl!(Record, k, input, losses);
dump_impl!(Snapshot, a, tunes, dot, twice, marks);

impl Snapshot {
    fn new(d: Data, track: bool) -> Self {
        let Data { a, tunes, dot, twice, marks } = d;
        Self {
            a: a.clone(),
            tunes: tunes.filter(|_| track).map(|t| t.to_vec()),
            dot: dot.to_vec(),
            twice,
            marks: marks.to_vec(),
        }
    }
}

impl Input<'_> {
    fn base(&self, xs: &[I], root: Option<&Relation>) -> Relation {
        let mut r = self.relation(xs);
        if let Some(base) = root {
            let prior = base.restrict(&select(&self.ix, xs));
            let bits = prior.batch.iter().flatten().flatten();
            for (a, &b) in r.batch.iter_mut().flatten().flatten().zip(bits) {
                *a = *a & b;
            }
        }
        r
    }

    fn run(&self, rounds: I, mode: u8, root: Option<&Relation>) -> angle_support::Out {
        assert!(mode < 4);
        self.sweep(rounds, mode, |pin| angle_support::pin(catalog(), pin, |xs| self.base(xs, root)))
    }

    /// A record for the archive, and the new row.
    fn save(&self, survivors: &[I], ids: &[I]) -> (Record, Bits) {
        let mut input = Bits::new(ids.len());
        let mut row = input.clone();
        for &x in &self.ix {
            input.add(x);
        }
        for &i in survivors {
            row.add(self.ix[i]);
        }
        let losses = if !self.ix.is_empty() && survivors.is_empty() {
            None
        } else {
            Some(self.ix.iter().copied().filter(|&x| !row.get(x)).map(|x| small(ids[x])).collect())
        };
        (Record { k: self.k.pack(), input, losses }, row)
    }
}

impl Solver {
    /// `t[:lanes[:rounds[:mode[:layers[:seed]]]]]`
    /// Mode bits: 1 track tunes; 2 joint. Defaults 0.
    /// Alternatively mode 4 (joint_reachability; rounds must be one).
    /// Use '*', '*2', ... instead of lanes for dynamic selection.
    /// Prefix '^' on lane selector to coalesce half jobs by symmetry.
    /// Narrow: rounds like "16sj" searches for cheap losses,
    /// using width-16 column sample, serial then joint. See pinned::narrow.
    /// Width ≤64, phases s/j/m (m: marker only), needs lane root relation.
    pub(super) fn angular(&mut self, args: &[&str]) {
        let sel = args.first().copied().unwrap_or("");
        let symmetry = sel.starts_with('^');
        let sel = sel.trim_start_matches('^');
        let (rounds, narrow) = probe::parse(args.get(1).copied().unwrap_or("2"));
        let mode = args.get(2).filter(|x| !x.is_empty()).map_or(0, |x| x.parse().unwrap());
        let layers = args.get(3).copied().unwrap_or("");

        let stamp = if mode == 4 { self.clock.tick() } else { self.clock.angular() };
        let vs = &self.net.nodes.vs;
        let dynamic = sel.strip_prefix('*');
        let mut js = jobs(&mut self.net.ls, if dynamic.is_none() { sel } else { "" }, layers);
        if let Some(d) = dynamic {
            spot(&mut js, vs, d.parse().unwrap_or(1));
        }
        if symmetry {
            seed::coalesce(&mut js, vs);
        }

        let opt = fire::options(args.get(4));
        let mut rs = if mode == 4 {
            assert_eq!(rounds, 1);
            let burns = par(
                &mut js,
                || (),
                |_, _, w| {
                    let i = w.input(vs, &self.roots);
                    let adj = w.rel.expect("need root relation").restrict(&i.ix);
                    let mut columns = i.relation(&(0..i.ix.len()).collect::<Vec<_>>());
                    for (a, &b) in columns
                        .batch
                        .iter_mut()
                        .flatten()
                        .flatten()
                        .zip(adj.batch.iter().flatten().flatten())
                    {
                        *a = *a & b;
                    }
                    let t = book().sp[w.k.sp].map(|e| e.t);
                    let no = angle_support::joint_reachability(t, &i.ray, &adj, &columns);
                    fire::run(w, &i, &columns, no, opt)
                },
            );
            fire::apply(&mut self.clock, &mut self.log, burns, opt)
        } else {
            assert!(opt.is_none());
            par(
                &mut js,
                || (),
                |_, _, w| {
                    let i = w.input(vs, &self.roots);
                    let old = if let Some(p) = narrow {
                        p.survivors(&i, w.rel.unwrap(), mode)
                    } else {
                        i.run(rounds, mode, w.rel).old
                    };
                    if old.len() == i.ix.len() {
                        return None;
                    }
                    let (rec, row) = i.save(&old, w.ids);
                    *w.row = row;
                    Some(rec)
                },
            )
        };
        if let Some(spec) = args.get(4).filter(|_| opt.is_none()) {
            seed::restrict(&mut js, &mut rs, vs, spec);
        }
        self.commit(stamp, rounds, mode, rs.into_iter().flatten().collect());
    }

    /// `R[:rounds[:mode]]` runs root pin on every lane and preserves pair losses.
    /// Defaults two rounds, mode 2.
    pub(super) fn root_pin(&mut self, args: &[&str]) {
        let rounds = args.first().map_or(2, |x| x.parse().unwrap());
        let mode = args.get(1).map_or(2, |x| x.parse().unwrap());
        assert!(rounds > 0);

        let stamp = self.clock.angular();
        let vs = &self.net.nodes.vs;
        let rs = par(
            &mut self.net.ls,
            || (),
            |_, _, l| {
                let k = L::root(l.id);
                let d = k.p.map(|p| data(vs, &self.roots, p.i));
                let i = Input::new(k, d, (0..l.ids.len()).collect(), l.rays.clone(), |_| false);

                let out = i.run(rounds, mode, l.rel.as_ref());
                let (rec, row) = i.save(&out.old, &l.ids);
                for (_, bits) in l.half.iter_mut().flatten() {
                    bits.cut(&row);
                }
                (rec, (select(&l.ids, &out.old), out.rel.unwrap()))
            },
        );

        // Propagation can further shrink the index sets. Install the new relation on the
        // surviving indices.
        let start = small(self.log.pin.iter().map(|b| b.archived().len()).sum());
        let (records, output): (_, Vec<_>) = rs.into_iter().unzip();
        self.commit(stamp, rounds, mode, records);
        let old = self
            .net
            .ls
            .iter_mut()
            .zip(output)
            .map(|(l, (ids, r))| {
                l.rel.replace(if ids == l.ids {
                    r
                } else {
                    let ix: Vec<_> = l.ids.iter().map(|x| ids.binary_search(x).unwrap()).collect();
                    r.restrict(&ix)
                })
            })
            .collect();
        self.log.root.remember(stamp, Some(start), &self.net.ls, old);
    }

    fn commit(&mut self, stamp: Stamp, rounds: I, mode: u8, records: Vec<Record>) {
        self.archive(stamp, rounds, mode, records);
        self.tidy();
    }

    fn archive(&mut self, stamp: Stamp, rounds: I, mode: u8, records: Vec<Record>) {
        let vs = &self.net.nodes.vs;
        let mut context = BTreeMap::new();
        let mut size = 0;
        for rec in &records {
            size += rec.losses.as_ref().map_or(1, Vec::len);
            let k = L::unpack(rec.k);
            for p in k.p {
                context
                    .entry(p.i)
                    .or_insert_with(|| Snapshot::new(data(vs, &self.roots, p.i), mode & 1 != 0));
            }
        }
        let lane = self.net.ls.iter().map(|l| l.ids.clone()).collect();
        self.log.pin.push(Batch { stamp, rounds, mode, records, context, lane, size });
    }
}

// Angular input replay.
use super::register::{
    CODE, HAS, LINK, SYM, Y,
    events::{MARK, mk_mark, record, sym},
};
use crate::band_claims::Pack;
use crate::relational_algebra::Bv;

impl Snapshot {
    fn as_data(&self) -> Data<'_> {
        Data {
            a: &self.a,
            tunes: self.tunes.as_deref(),
            dot: &self.dot,
            twice: self.twice,
            marks: &self.marks,
        }
    }
}

struct Archive<'a> {
    file: &'a EdgeData,
    start: Vec<I>,
}

impl Archive<'_> {
    fn record(&self, idx: u32) -> (&Batch, &Record) {
        let idx = idx as I;
        let i = self.start.partition_point(|&x| x <= idx) - 1;
        let b = &self.file.pin[i];
        (b, &b.records[idx - self.start[i]])
    }
}

impl angle_support::Archive for Archive<'_> {
    fn jwl<'a>(
        &self,
        p: &mut Pack<'a>,
        i: &'a crate::relational_rules::Instance,
        windows: &[Option<(Stamp, Stamp)>],
    ) -> (crate::relational_algebra::Table, crate::relational_algebra::Table) {
        root::adj::compact("E.JWL", p, self.file, i, windows)
    }

    fn root_death(&self, x: I, d: I, y: I) -> Option<Stamp> {
        self.file.root_death(x, d, y)
    }
    fn death(&self) -> Option<crate::relational_algebra::Table> {
        Some(rlist::death(self.file))
    }
    fn len(&self) -> I {
        *self.start.last().unwrap()
    }
    fn stamp(&self, idx: u32) -> Stamp {
        self.record(idx).0.stamp
    }

    fn replay(&self, jobs: &[u32], use_job: &mut dyn FnMut(u32, angle_support::Replay)) {
        for &idx in jobs {
            let (b, row) = self.record(idx);
            let k = L::unpack(row.k);
            let ids: Vec<_> = row.input.iter().map(|i| b.lane[k.sp][i]).collect();
            let data = k.p.map(|p| b.context[&p.i].as_data());
            let ray = select(rays(), &ids);
            let input = Input::new(k, data, ids, ray, |y| self.file.wants[y] & 1 != 0);
            input.sweep(b.rounds, b.mode, |pin| {
                use_job(
                    idx,
                    angle_support::Replay {
                        key: Bv::from_fn(LINK, |i| (row.k >> (64 * i)) as u64),
                        job: angle_support::Job::Pin {
                            input: pin,
                            init: Box::new(|xs| {
                                let mut r = input.relation(xs);
                                self.file.cut_root(b.stamp, k.sp, &select(&input.ix, xs), &mut r);
                                r
                            }),
                            pins: None,

                            symbol: Box::new(|j| Bv::new(Y, input.ix[j])),
                            port: Box::new(|r| (k.p[r].i, data[r].a)),
                        },
                        mark: Box::new(|j| Bv::new(MARK, mk_mark(input.need[j]))),
                    },
                );
            });
        }
    }
}

pub(super) fn register<'a>(
    p: &mut Pack<'a>,
    f: &'a EdgeData,
    i: &'a crate::relational_rules::Instance,
) {
    let mut start = vec![0];
    for b in &f.pin {
        start.push(start.last().unwrap() + b.archived().len());
    }
    let archive = Archive { file: f, start };
    angle_support::register(p, i, "E", Box::new(archive));

    record(
        p,
        SYM,
        "PinSym",
        (CODE + Y, 32),
        move |emit| {
            let mut j = 0;
            for b in &f.pin {
                for row in b.archived() {
                    if let Some(losses) = &row.losses {
                        for &y in losses {
                            emit(sym(row.k, y), small(b.stamp), j);
                        }
                    }
                    j += 1;
                }
            }
        },
        |s, t| {
            let a = s.root();
            angle_support::ban(s, a, "E", t);
        },
    );

    record(
        p,
        HAS,
        "PinHas",
        (CODE, 32),
        move |emit| {
            let mut j = 0;
            for b in &f.pin {
                for row in b.archived() {
                    if row.losses.is_none() {
                        emit(row.k, small(b.stamp), j);
                    }
                    j += 1;
                }
            }
        },
        |s, t| {
            let a = s.root();
            angle_support::ban(s, a, "E", t);
        },
    );
}
// Among half jobs for crown contexts, estimate cost for forcing unreality
// by a mark, and retain only jobs for cheapest such mark(s).
pub(super) fn spot(js: &mut Vec<rows::Work<'_>>, vs: &[VVert], keeps: I) {
    // Add 1000 for lane-weighted version.
    let weighted = keeps >= 1000;
    let keeps = keeps % 1000;
    let mut scores = vec![[0usize; 27]; vs.len()];
    let interest = |w: &rows::Work<'_>| -> (I, u32) {
        let sp = book().sp[w.k.sp];
        let r = (w.k.p[0].i < 4) as usize;
        let port = w.k.p[r];
        let v = &vs[port.i];
        let mut hits = 0;
        if v.live() && v.t < T {
            for &k in &v.sym {
                let g = k.mul(port.g);
                let p = g.p(v.t, sp[r].p);
                if node::ori(v.t)[p].1 == (r, g) {
                    hits |= v.dot[p];
                }
            }
        }
        (v.ctx, hits)
    };
    for w in &*js {
        let (i, hits) = interest(w);
        for j in bits(hits as u64) {
            scores[i][j] +=
                (w.row.count() + 200).pow(2) * if weighted && w.k.sp == 27 { 9 } else { 1 };
        }
    }
    let mask: Vec<u32> = scores.iter().zip(vs).map(|(s, v)| best(s, v, keeps)).collect();
    js.retain(|w| {
        let (i, h) = interest(w);
        h & mask[i] != 0
    });
}

fn best(scores: &[usize], v: &VVert, keeps: usize) -> u32 {
    if !v.live() {
        return 0;
    }
    let mut js = (0..v.n).collect::<Vec<_>>();
    js.sort_by_key(|&j| scores[j]);
    js.into_iter().take(keeps).map(|j| 1 << j).sum()
}

mod volley;

/// Split heuristic: see how easy it might be for spot jobs to retire
/// a child. Try a narrow-column probe on pivots supporting one mark;
/// no claims stored and the probe is optimistic about other constraints.
/// Expected to be used when a root relation is present.
pub(super) struct Probe<'a> {
    pivots: Vec<Vec<Option<(&'a LaneX, L, I, &'a Bits, I)>>>,
    roots: &'a [Dyads; 4],
}

impl<'a> Probe<'a> {
    pub(super) fn new(ls: &'a [LaneX], vs: &[VVert], roots: &'a [Dyads; 4]) -> Self {
        let mut pivots: Vec<_> = vs
            .iter()
            .map(|v| if v.live() && v.t == D { vec![None; v.dot.len()] } else { vec![] })
            .collect();
        for l in ls {
            for r in 0..2 {
                for &(port, ref row) in &l.half[r] {
                    let ps = &mut pivots[port.i];
                    if !ps.is_empty() {
                        let p = port.pivot(l.sp()[r]);
                        if node::ori(D)[p].1 == (r, port.g) {
                            ps[p] = Some((l, L::half(l.id, r, port), r, row, row.count()));
                        }
                    }
                }
            }
        }
        Self { pivots, roots }
    }

    pub(super) fn cost(&self, id: I, v: &VVert) -> u64 {
        let pv = &self.pivots[id];
        let mut sums = [0u64; 27];
        let mut np = [0u64; 27];
        let price = |p: I| {
            pv[p].map(|x| (x.4 as u64 + 200) * if x.1.sp == 27 { 3 } else { 1 }).unwrap_or(0)
        };
        for &p in &v.a.ps {
            let fee = price(p);
            for m in bits(v.dot[p] as u64) {
                np[m] += 1;
                sums[m] += fee * fee;
            }
        }
        let raw = v.a.ps.len() as u64 * 64;
        let Some(m) = (0..v.n).min_by_key(|&m| sums[m]) else {
            return raw;
        };
        let mut pivots: Vec<_> =
            v.a.ps.iter().copied().filter(|&p| v.dot[p] >> m & 1 != 0 && pv[p].is_some()).collect();

        pivots.sort_by_key(|&p| std::cmp::Reverse(price(p)));
        for p in pivots {
            let (l, k, r, row, _) = pv[p].unwrap();
            let g = k.p[r].g;
            let d = from_fn(|s| {
                if s == r {
                    Data { a: &v.a, dot: &v.dot, tunes: None, twice: v.twice, marks: &v.marks }
                } else {
                    Data {
                        a: &self.roots[l.sp()[s].t],
                        dot: &[],
                        tunes: None,
                        twice: 0,
                        marks: &[],
                    }
                }
            });
            let ix: Vec<_> = row
                .iter()
                .filter(|&j| {
                    let y = l.rays[j];
                    v.a.get(p, g.gap(y.gap(r)), g.p(D, y.q[r]))
                })
                .collect();
            if ix.is_empty() {
                continue;
            }
            let ray = select(&l.rays, &ix);
            let i = Input::new(k, d, ix, ray, |_| false);
            let spec = probe::parse("16j").1.unwrap();
            let len = spec.survivors(&i, l.rel.as_ref().unwrap(), 2).len();
            if len != 0 {
                let width = len as u64 + 100 * np[m];
                return raw * 3 / 4 + raw / 4 * width / (width + 500);
            }
        }
        0
    }
}
