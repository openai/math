//! Local consistency at scenes.

use super::*;

/// reason uses near corner, backstep, and rotations near + far
pub(super) struct Reason {
    pub near: I,
    pub backstep: bool,
    pub near_k: G,
    pub far_k: G,
}

impl Reason {
    fn encode(&self) -> u32 {
        assert!(self.near_k.0 < 2048 && self.far_k.0 < 2048);
        small(self.near + (self.backstep as I) * 4 + (self.near_k.0 << 3) + (self.far_k.0 << 14))
    }

    pub fn decode(x: u32) -> Self {
        let i = x as I;
        Self { near: i & 3, backstep: i & 4 != 0, near_k: G((i >> 3) & 2047), far_k: G(i >> 14) }
    }
}

/// Losses per square. Endpoints encoded as corner + 4 * domain index.
#[derive(Default)]
pub(super) struct Losses {
    pub sq: I,
    pub ports: [Vec<u64>; 4],
    /// (rank, list of (endpoint, no partner at corner))
    pub one: Vec<(Stamp, Vec<(u16, u8)>)>,
    /// (rank, list of (endpoints, no middle at corner))
    pub path: Vec<(Stamp, Vec<(u16, u16, u8)>)>,
    /// (rank, list of (endpoints, projected jet))
    pub jet: Vec<(Stamp, Vec<(u16, u16, u32)>)>,
    /// Final pair edits already missing in starting whitelist
    pub miss: (Stamp, Vec<(u16, u16)>),
}
dump_impl!(Losses, sq, ports, one, path, jet, miss);

impl Losses {
    pub fn counts(&self) -> [I; 4] {
        [
            self.one.iter().map(|p| p.1.len()).sum(),
            self.path.iter().map(|p| p.1.len()).sum(),
            self.jet.iter().map(|p| p.1.len()).sum(),
            self.miss.1.len(),
        ]
    }
}

fn end(u: I, i: I) -> u16 {
    short(u + 4 * i)
}

type Matrix = [[Vec<Bits>; 4]; 4];

pub(super) struct Graph {
    active: Vec<I>,
    initial: Matrix,
    // Per active corner
    live: [Bits; 4],
    // Pair possibilities (only between live vertices)
    edge: Matrix,
    losses: Losses,
}

impl Graph {
    pub fn new(sq: I, q: &QScene) -> Self {
        let active: Vec<I> = (0..4).filter(|&u| !q.dom[u].is_empty()).collect();
        let live = from_fn(|u| {
            let mut b = Bits::new(q.dom[u].len());
            for (i, &ok) in q.ok[u].iter().enumerate() {
                assert!(ok, "expected initial scene");
                b.add(i);
            }
            b
        });

        // Start full; intersect every required arc
        let mut edge: Matrix = Default::default();
        for &u in &active {
            for &v in &active {
                if u != v {
                    edge[u][v] = vec![live[v].clone(); q.dom[u].len()];
                }
            }
        }
        for a in &q.arc {
            if !a.need {
                continue;
            }
            let [u, v] = a.u;
            let mut xy = vec![Bits::new(q.dom[v].len()); q.dom[u].len()];
            let mut yx = vec![Bits::new(q.dom[u].len()); q.dom[v].len()];
            for &([i, j], _) in &a.j {
                xy[i].add(j);
                yx[j].add(i);
            }
            for (x, y) in edge[u][v].iter_mut().zip(&xy) {
                x.cut(y);
            }
            for (x, y) in edge[v][u].iter_mut().zip(&yx) {
                x.cut(y);
            }
        }
        Self {
            active,
            live,
            initial: edge.clone(),
            edge,
            losses: Losses {
                sq,
                ports: from_fn(|u| q.dom[u].iter().copied().map(port).collect()),
                ..Default::default()
            },
        }
    }

    /// Apply the deletions to the scene.
    pub fn finish(mut self, rank: Stamp, q: &mut QScene) -> Losses {
        for &u in &self.active {
            for (i, x) in q.ok[u].iter_mut().enumerate() {
                *x = self.live[u].get(i);
            }
        }

        let mut miss = vec![];
        for a in &mut q.arc {
            let [u, v] = a.u;
            a.j.retain(|&([i, j], _)| {
                if !q.ok[u][i] || !q.ok[v][j] || self.edge[u][v][i].get(j) {
                    return true;
                }
                if !self.initial[u][v][i].get(j) {
                    miss.push((end(u, i), end(v, j)));
                }
                false
            });
        }
        unique(&mut miss);
        self.losses.miss = (rank, miss);
        self.losses
    }

    pub fn pairs(&self, u: I, v: I, mut f: impl FnMut(I, I)) {
        for i in self.live[u].iter() {
            for j in self.edge[u][v][i].iter() {
                f(i, j);
            }
        }
    }

    /// Vertex deletions, synchronous
    fn vertex(&mut self, rank: Stamp) -> bool {
        let mut ban = vec![];
        for &u in &self.active {
            let mut dead = vec![];
            for i in self.live[u].iter() {
                if let Some(&w) = self.active.iter().find(|&&v| v != u && !self.edge[u][v][i].any())
                {
                    dead.push(i);
                    ban.push((end(u, i), w as u8));
                }
            }
            for i in dead {
                self.live[u].del(i);
            }
        }
        if ban.is_empty() {
            return false;
        }
        // Remove stale edges
        for &u in &self.active {
            for &v in &self.active {
                for (i, e) in self.edge[u][v].iter_mut().enumerate() {
                    if self.live[u].get(i) {
                        e.cut(&self.live[v]);
                    } else {
                        e.clear();
                    }
                }
            }
        }
        self.losses.one.push((rank, ban));
        true
    }

    /// Pair deletions by path test
    fn path(&mut self, rank: Stamp) -> bool {
        let mut ban = vec![];
        for &u in &self.active {
            for &v in &self.active {
                if u >= v {
                    continue;
                }
                // cheaper reason first
                let mut mid: Vec<_> =
                    self.active.iter().copied().filter(|&w| w != u && w != v).collect();
                if mid.is_empty() {
                    continue;
                }
                mid.sort_by_key(|&w| self.losses.ports[w].len());
                self.pairs(u, v, |i, j| {
                    for &w in &mid {
                        if !self.edge[u][w][i].any_and(&self.edge[v][w][j]) {
                            ban.push((end(u, i), end(v, j), w as u8));
                            break;
                        }
                    }
                });
            }
        }
        if ban.is_empty() {
            return false;
        }
        self.remove(&ban);
        self.losses.path.push((rank, ban));
        true
    }

    /// Bounded alternation
    pub fn close(&mut self, clock: &mut Clock, ac_only: bool) {
        for _ in 0..24 {
            let s = wave(clock);
            if self.vertex(s) {
                continue;
            }
            if ac_only || !self.path(s) {
                break;
            }
        }
    }

    fn remove<W>(&mut self, ban: &[(u16, u16, W)]) {
        for &(x, y, _) in ban {
            let (x, y) = (x as I, y as I);
            let (u, v, i, j) = (x % 4, y % 4, x / 4, y / 4);
            self.edge[u][v][i].del(j);
            self.edge[v][u][j].del(i);
        }
    }

    /// Delete pairs excluded on account of banned jets
    pub fn restrict(
        &mut self,
        rank: Stamp,
        u: I,
        v: I,
        mut test: impl FnMut(I, I) -> Option<Reason>,
    ) -> bool {
        let mut ban = vec![];
        self.pairs(u, v, |i, j| {
            if let Some(r) = test(i, j) {
                ban.push((end(u, i), end(v, j), r.encode()));
            }
        });
        if ban.is_empty() {
            return false;
        }
        self.remove(&ban);
        self.losses.jet.push((rank, ban));
        true
    }
}
