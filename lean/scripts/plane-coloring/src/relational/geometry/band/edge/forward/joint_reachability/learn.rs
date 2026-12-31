//! Recover clauses by re-solving the interdiction problem
//! on a layered arc graph. A certificate heuristic, not trusted.

use super::*;
use angular::JointReachability;
// Group jobs by spine and anchor zone (determines arc topology),
// then by anchor. Versions within group: one per epoch in which
// the root relation *and* ray set are constant; use the earliest
// corresponding job stamp on this spine.
pub(super) fn all(f: &EdgeData) -> IR {
    let timer = std::time::Instant::now();
    let rows: Vec<_> = angular::convoy_losses(f).collect();
    // Rays in lane only diminish; length tracks the set.
    let epoch = |r: &JointReachability| (r.k.sp, f.root_steps(r.stamp), r.ids.len());
    let mut first = HashMap::new();
    for r in &rows {
        let s = first.entry(epoch(r)).or_insert(Stamp::MAX);
        *s = (*s).min(r.stamp);
    }

    let mut jobs = vec![];
    let mut groups = BTreeMap::new();
    for r in &rows {
        let stamp = first[&epoch(r)];
        for &y in r.losses {
            let y = y as I;
            groups.entry((r.k.sp, zone(rays()[y]))).or_insert_with(Vec::new).push((
                stamp,
                y,
                (jobs.len(), r),
            ));
            jobs.push(Job { k: r.k, rank: small(r.stamp - 1), c: I::MAX });
        }
    }
    let mut groups: Vec<_> = groups.into_iter().collect();
    groups.sort_by_key(|(_, g)| std::cmp::Reverse(g.len() * g[0].2.1.ids.len()));
    eprintln!("Learning Convoy library: {} jobs in {} groups", jobs.len(), groups.len());
    let results = par(
        &mut groups,
        || (),
        |_, _, ((sp, z), g)| {
            g.sort_unstable_by_key(|&(stamp, y, (i, _))| (stamp, y, i));
            let mut library = Vec::new();
            let mut left = g.as_mut_slice();
            while !left.is_empty() {
                // Segment when lane gets much smaller.
                let initial = left[0].2.1.ids;
                let n = left.partition_point(|x| x.2.1.ids.len() * 3 >= initial.len() * 2);
                let (batch, rest) = left.split_at_mut(n);
                left = rest;

                let eras: Vec<_> = batch
                    .chunk_by(|a, b| a.0 == b.0)
                    .map(|e| (small(e[0].0 - 1), e[0].2.1.ids))
                    .collect();
                let mut domain = Domain::new(f, *sp, *z, &eras);

                batch.sort_unstable_by_key(|&(stamp, y, (i, _))| (y, stamp, i));
                for section in batch.chunk_by(|a, b| a.1 == b.1) {
                    domain.run(f, section, &mut library);
                }
            }
            library
        },
    );

    drop(groups);
    let mut clauses = Vec::with_capacity(results.iter().map(Vec::len).sum());
    let mut obligations = 0;
    for (cl, wins) in results.into_iter().flatten() {
        obligations += cl.outlets.len() * wins.len();
        for j in wins {
            jobs[j].c = clauses.len();
        }
        clauses.push(cl);
    }
    let blocks: I = clauses.iter().map(|c| c.blockers.len()).sum();
    let outlets: I = clauses.iter().map(|c| c.outlets.len()).sum();
    let flips: I = clauses.iter().map(|c| c.phi.1.len()).sum();
    eprintln!(
        "Convoy learning {} losses {:.2}s clauses {} outlets {outlets}×wins={obligations} blocks {blocks} flips {flips}",
        jobs.len(),
        timer.elapsed().as_secs_f64(),
        clauses.len()
    );
    IR { jobs, clauses }
}

struct Domain {
    sp: I,
    ty: [I; 2],
    states: Vec<(u32, u32)>, // (key, incident through rank)
    labels: Vec<Label>,
    local: Vec<I>,                  // first era lane index by label
    index: BTreeMap<u32, Vec<u32>>, // current lane index by first
    cache: optimizer::Cache,
}

fn zone(y: Ray) -> Zone {
    Zone { slot: y.slot(), layer: y.end() as I }
}
fn cell(d: I, side: bool) -> I {
    if side || d % 2 == 1 { d / 2 } else { (d / 2 + 5) % 6 }
}

impl Domain {
    fn new(f: &EdgeData, sp: I, p: Zone, eras: &[(u32, &[I])]) -> Self {
        let (first, ids) = eras[0];
        // Expiry by last era of ray
        let mut through = vec![first; ids.len()];
        let mut lane = BTreeMap::new();
        for &(rank, living) in eras {
            let mut ix = vec![u32::MAX; ids.len()];
            let mut i = 0;
            for (j, &x) in living.iter().enumerate() {
                while ids[i] != x {
                    i += 1;
                }
                through[i] = rank;
                ix[i] = small(j);
            }
            lane.insert(rank, ix);
        }
        let ty = book().sp[sp].map(|r| r.t);

        let adj = angle_support::adjacency();
        let ray = |j: I| adj.rays[j];
        let span = &adj.spine[sp];
        let mut start = vec![None; span.len()];
        let mut labels = vec![];
        let mut local = vec![];
        for (i, &x) in ids.iter().enumerate() {
            start[x - span.start] = Some(labels.len());
            let q = zone(ray(x));
            for k in p.orders(q) {
                labels.push((x, gap(p.slot, q.slot, k)));
                local.push(i);
            }
        }

        // Directed arcs respect AWL (positive root evidence z then x).
        // Consecutive slots share phase comparison, hence label offsets.
        let mut arcs = vec![];
        let mut states = vec![];
        let mut index = HashMap::new();
        for &x in ids {
            let a = start[x - span.start].unwrap();
            for &z in &adj.right[x] {
                let Some(b) = start[z - span.start] else { continue };
                let birth = small(f.pair_birth(z, 10, x).unwrap_or(u32::MAX as I));
                if birth <= first {
                    continue;
                }
                let until = (birth - 1).min(through[local[a]]).min(through[local[b]]);
                for (h, _) in p.orders(zone(ray(x))).enumerate() {
                    let d = labels[a + h].1;
                    let mut state = |side| {
                        let sig = |x| angle_support::joint_sig(ty, ray(x), side);
                        let key = small(
                            sig(x)
                                | (sig(z) << 8)
                                | (cell(ray(x).d, side) << 16)
                                | (cell(d, side) << 19),
                        );
                        let i = *index.entry(key).or_insert_with(|| {
                            states.push((key, first));
                            states.len() - 1
                        });
                        states[i].1 = states[i].1.max(until);
                        i
                    };
                    arcs.push(optimizer::A {
                        src: state(false),
                        dst: state(true),
                        seam: d == 0,
                        until,
                        x: a + h,
                        z: b + h,
                    });
                }
            }
        }
        let cache = optimizer::Cache::new(states.len(), &arcs);
        Domain { sp, ty, states, labels, local, index: lane, cache }
    }

    fn run(
        &mut self,
        f: &EdgeData,
        inputs: &[(Stamp, I, (I, &JointReachability))],
        output: &mut Vec<(Clause, Vec<I>)>,
    ) {
        use optimizer::{FREE, NA, NOTE, ROOT, STATIC, SYM};
        let y = inputs[0].1;
        let ray = rays();
        // Blocker bans with their prices and date when available.
        let root: Vec<_> = self
            .labels
            .iter()
            .map(|&(x, d)| {
                // Only diagonal labels at zero gap.
                if d == 0 && x != y {
                    (FREE, 0)
                } else if static_block(self.sp, y, d, x) {
                    (STATIC, 0)
                } else if let Some(b) = f.pair_birth(y, d, x) {
                    (ROOT, small(b))
                } else {
                    (NA, 0)
                }
            })
            .collect();
        let mut jobs = vec![];
        for &(stamp, _, (_, r)) in inputs {
            let rank = small(stamp - 1);
            let index = &self.index[&rank];
            let gs = r.k.p.map(|p| p.g);
            let map = std::array::from_fn::<_, 2, _>(|j| &ty(self.ty[j]).perm[gs[j].0]);
            let q = |j: I, x: I| map[j][ray[x].q[j]];
            // Outlet prices. Also consider labels involving dead rays:
            // a job might reuse a clause of earlier rank.
            let row: Vec<_> = self
                .labels
                .iter()
                .enumerate()
                .map(|(i, &(x, d))| {
                    if root[i].0 <= STATIC {
                        NA
                    } else if (0..2).any(|j| !r.data[j].a.get(q(j, y), gs[j].gap(d), q(j, x))) {
                        NOTE
                    } else if index[self.local[i]] == u32::MAX
                        || !r.input.get(index[self.local[i]] as I)
                    {
                        SYM
                    } else {
                        NA
                    }
                })
                .collect();
            jobs.push((rank, row));
        }
        for (cut, wins) in self.cache.learn(&root, &jobs) {
            let rank = cut.rank;
            let mut outlets = select(&self.labels, &cut.outlets);
            outlets.sort_unstable();
            let blockers = select(&self.labels, &cut.roots);
            output.push((
                Clause {
                    rank,
                    sp: self.sp,
                    y,
                    outlets,
                    blockers,
                    phi: self.compress(&cut.phi, rank),
                },
                wins.into_iter().map(|j| inputs[j].2.0).collect(),
            ));
        }
    }

    fn compress(&self, phi: &[bool], rank: u32) -> (u64, Vec<u32>) {
        let mut count = [0i32; 64];
        for (&b, &(k, t)) in phi.iter().zip(&self.states) {
            if rank > t {
                continue;
            }
            count[(k >> 16) as I] += if b { 1 } else { -1 };
        }
        let mut default = 0;
        for (j, n) in count.into_iter().enumerate() {
            if n > 0 {
                default |= 1u64 << j;
            }
        }
        let mut flips = vec![];
        for (&b, &(k, t)) in phi.iter().zip(&self.states) {
            if rank > t {
                continue;
            }
            if b != (default >> (k >> 16) & 1 != 0) {
                flips.push(k);
            }
        }
        flips.sort_unstable();
        (default, flips)
    }
}
