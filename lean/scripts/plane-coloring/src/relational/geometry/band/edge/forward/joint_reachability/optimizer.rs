//! Joint reachability clause heuristic for these Band instances (untrusted).
//!
//! For a job with a putative arc obstruction, produce a Boolean state
//! potential φ and a short list of bans making a drop (or missing strict
//! rise on the seam) impossible.
//!
//! Each arc can be interdicted by banning either of two labels. Charge
//! every ordered transition that violates φ an approximate weighted
//! cover cost on its active arcs. Minimize by a flow. Prices
//! are rough, and in particular this does not fully account for sharing
//! a ban between transitions.
//!
//! Reuse clauses for other jobs in the batch (deterministic batch
//! independent of demand).

use std::collections::HashMap;

pub struct A {
    pub until: u32,
    pub src: usize,
    pub dst: usize,
    pub seam: bool,
    pub x: usize,
    pub z: usize,
}

pub struct Clause {
    pub rank: u32,
    pub phi: Vec<bool>,
    pub roots: Vec<usize>,
    pub outlets: Vec<usize>,
}

// Estimated charge per label used (or NA if unavailable).
// Root bans can be used for all jobs; outlet bans must work in each
// job the clause covers. FREE is only for labels where the arcs are
// excluded altogether: no ban needed, so ignored in output.
pub const FREE: u8 = 0;
pub const STATIC: u8 = 1;
pub const ROOT: u8 = 8;
pub const NOTE: u8 = 5;
pub const SYM: u8 = 15;
pub const NA: u8 = 255;

const INF: usize = usize::MAX / 4;

struct Group {
    src: usize,
    dst: usize,
    start: usize,
    active: usize,
    stop: usize,
}

pub struct Cache {
    n: usize, // states in 0..n; terminals n, n+1
    groups: Vec<Group>,
    flow: Flow,
    arcs: Vec<Pair>,
    until: Vec<u32>,
}

#[derive(Copy, Clone)]
struct Pair(u32, u32);

impl Cache {
    pub fn new(n: usize, arcs: &[A]) -> Self {
        let mut groups = vec![];
        let mut index = HashMap::new();
        let mut buf = vec![];
        for a in arcs {
            let mut add = |src, dst| {
                let i = *index.entry((src, dst)).or_insert_with(|| {
                    groups.push(Group { src, dst, start: 0, stop: 0, active: 0 });
                    buf.push(vec![]);
                    groups.len() - 1
                });
                buf[i].push((a.until, Pair(a.x.try_into().unwrap(), a.z.try_into().unwrap())));
            };
            if a.seam {
                // Strict rise ↔ (source is low) ∧ (destination high).
                add(n, a.dst);
                add(a.src, n + 1);
            } else if a.src != a.dst {
                add(a.src, a.dst);
            }
        }

        let edges: Vec<_> = groups.iter().map(|g| (g.src, g.dst)).collect();
        let flow = Flow::new(n + 2, &edges);
        let mut until = Vec::with_capacity(arcs.len());
        let mut flat = Vec::with_capacity(arcs.len());
        for (g, mut list) in groups.iter_mut().zip(buf) {
            list.sort_by_key(|p| std::cmp::Reverse(p.0));
            g.start = flat.len();
            for (t, p) in list {
                until.push(t);
                flat.push(p);
            }
            g.stop = flat.len();
        }
        Cache { n, groups, flow, arcs: flat, until }
    }

    /// Fixed anchor. Job ranks determine available arcs (only diminish)
    /// and root bans (only grow). Caller expects for each job a feasible
    /// potential after banning all available labels. Independent of prior calls.
    pub fn learn(
        &mut self,
        root: &[(u8, u32)],
        jobs: &[(u32, Vec<u8>)],
    ) -> Vec<(Clause, Vec<usize>)> {
        let m = self.groups.len();
        let mut cap = vec![0; m];

        let mut demand = Vec::<(Clause, Vec<usize>)>::new();
        let mut cost = vec![0; root.len()];
        let mut budget = vec![0; root.len()];
        let mut pay = vec![];

        let mut fixed = vec![NA; root.len()];
        // Earlier rank and relatively hard jobs first
        let mut order = vec![];
        for (j, (rank, row)) in jobs.iter().enumerate() {
            let score = row.iter().filter(|&&x| x < NA).count();
            order.push((*rank, score, j));
        }
        order.sort_unstable();

        let mut current = None;
        for g in &mut self.groups {
            g.active = g.stop;
        }
        while let Some(&(rank, _, j)) = order.first() {
            if current != Some(rank) {
                for g in &mut self.groups {
                    while g.active > g.start && self.until[g.active - 1] < rank {
                        g.active -= 1;
                    }
                }
                current = Some(rank);
            }
            let row = &jobs[j].1;
            for (i, &(r, t)) in root.iter().enumerate() {
                fixed[i] = if t <= rank { r } else { NA };
                cost[i] = match fixed[i].min(row[i]) {
                    NA => INF,
                    p => p as usize,
                };
            }
            for (c, g) in cap.iter_mut().zip(&self.groups) {
                *c = pack(&self.arcs[g.start..g.active], &cost, &mut budget);
            }
            let mut phi = self.flow.cut(&cap, self.n, self.n + 1);

            pay.clear();
            for g in &self.groups {
                if phi[g.src] && !phi[g.dst] {
                    pay.extend_from_slice(&self.arcs[g.start..g.active]);
                }
            }
            phi.truncate(self.n);
            let banned = cover(&pay, &cost, &mut budget);
            let required: Vec<_> = banned.iter().copied().filter(|&x| fixed[x] == NA).collect();
            let mut wins = vec![];
            order.retain(|&(_, _, j)| {
                let row = &jobs[j].1;
                if required.iter().any(|&x| row[x] == NA) {
                    return true;
                }
                wins.push(j);
                false
            });
            assert!(!wins.is_empty());

            // Assign optional bans to outlets too if uniformly cheap.
            let (outlets, roots) =
                banned.into_iter().partition(|&x| wins.iter().all(|&j| jobs[j].1[x] < fixed[x]));
            demand.push((Clause { rank, phi, roots, outlets }, wins));
        }
        demand
    }
}

// Greedy dual packing for weighted vertex cover. As finite weights
// (even summed) are tiny compared to INF here, each arc packs until
// at least one of its ends saturates, unless both have infinite cost.
// Arc labels x,z distinct.
fn pack(arcs: &[Pair], cost: &[usize], b: &mut [usize]) -> usize {
    for &Pair(x, z) in arcs {
        let (x, z) = (x as usize, z as usize);
        b[x] = cost[x];
        b[z] = cost[z];
    }
    let mut load = 0;
    for &Pair(x, z) in arcs {
        let (x, z) = (x as usize, z as usize);
        let w = b[x].min(b[z]);
        if w >= INF / 2 {
            return INF;
        }
        b[x] -= w;
        b[z] -= w;
        load += w;
    }
    load
}

fn cover(arcs: &[Pair], cost: &[usize], b: &mut [usize]) -> Vec<usize> {
    assert!(pack(arcs, cost, b) < INF);

    // Use only labels whose budget is exhausted: forced choices first.
    let mut used = vec![false; cost.len()];
    for &Pair(x, z) in arcs {
        let (x, z) = (x as usize, z as usize);
        if b[x] > 0 {
            used[z] = true;
        }
        if b[z] > 0 {
            used[x] = true;
        }
    }
    for &Pair(x, z) in arcs {
        let (x, z) = (x as usize, z as usize);
        if !used[x] && !used[z] {
            used[if cost[x] <= cost[z] { x } else { z }] = true;
        }
    }
    (0..used.len()).filter(|&i| used[i] && cost[i] > 0).collect()
}

// Highest-label push-relabel with periodic global relabeling.
// Stop with preflow; only need the cut.
struct Flow {
    adj: Vec<Vec<(usize, usize)>>,
    cap: Vec<usize>,
}

impl Flow {
    fn new(n: usize, edges: &[(usize, usize)]) -> Self {
        let mut adj = vec![vec![]; n];
        for (i, &(a, b)) in edges.iter().enumerate() {
            adj[a].push((b, i * 2));
            adj[b].push((a, i * 2 + 1));
        }
        Self { adj, cap: vec![0; edges.len() * 2] }
    }

    fn cut(&mut self, c: &[usize], s: usize, t: usize) -> Vec<bool> {
        let m = c.len();
        let n = self.adj.len();
        let hi = 1 + c.iter().filter(|&&x| x < INF).sum::<usize>();
        assert!(hi < usize::MAX / (m + 1));
        for (j, &x) in c.iter().enumerate() {
            self.cap[j * 2] = x.min(hi);
            self.cap[j * 2 + 1] = 0;
        }

        let mut extra = vec![0; n];
        for &(a, i) in &self.adj[s] {
            let x = self.cap[i];
            self.cap[i] = 0;
            self.cap[i ^ 1] += x;
            extra[a] += x;
        }

        let mut q = Vec::with_capacity(n);
        let mut height = vec![n; n];
        let mut pos = vec![0; n];
        let mut buckets = vec![vec![]; n];
        loop {
            // Reverse BFS in residual graph; finite heights bound
            // distance to sink from below, height n means unreachable.
            height.fill(n);
            pos.fill(0);
            for b in &mut buckets {
                b.clear();
            }
            height[t] = 0;
            q.clear();
            q.push(t);
            let mut top = 0;
            let mut head = 0;
            while head < q.len() {
                let a = q[head];
                head += 1;
                let h = height[a] + 1;
                for &(b, i) in &self.adj[a] {
                    if height[b] == n && self.cap[i ^ 1] != 0 {
                        height[b] = h;
                        q.push(b);
                        if extra[b] > 0 {
                            buckets[h].push(b);
                            top = h;
                        }
                    }
                }
            }
            if top == 0 {
                assert!(height[s] == n);
                return height.iter().map(|&h| h == n).collect();
            }

            // Push along decreasing heights. Queue only vertices with
            // excess and height in 1..n; never need to process level 0.
            let mut work = 0;
            while top > 0 && work < 2 * m + n {
                let Some(a) = buckets[top].pop() else {
                    top -= 1;
                    continue;
                };
                while pos[a] < self.adj[a].len() {
                    let (b, i) = self.adj[a][pos[a]];
                    if height[b] + 1 == top && self.cap[i] != 0 {
                        if extra[b] == 0 && top > 1 {
                            buckets[top - 1].push(b);
                        }
                        let x = self.cap[i].min(extra[a]);
                        self.cap[i] -= x;
                        self.cap[i ^ 1] += x;
                        extra[b] += x;
                        extra[a] -= x;
                        if extra[a] == 0 {
                            break;
                        }
                    }
                    pos[a] += 1;
                }
                if extra[a] != 0 {
                    work += 1 + self.adj[a].len();
                    let mut h = n;
                    for &(b, i) in &self.adj[a] {
                        if self.cap[i] != 0 {
                            h = h.min(height[b] + 1);
                        }
                    }
                    height[a] = h;
                    pos[a] = 0;
                    if h < n {
                        top = h;
                        buckets[h].push(a);
                    }
                }
            }
        }
    }
}
