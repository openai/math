//! Static joint transition graph, shared across anchors.

use super::*;
use std::{cmp::Reverse, sync::OnceLock};

pub(super) struct Map {
    pub start: usize,
    pub ray: &'static [Ray],
    pub t: [usize; 2],
    /// Base keys; double index for State, as in walk.
    pub base: Vec<usize>,
    pub ids: HashMap<usize, usize>,

    /// All statically adjacent pairs. Groups of parallel edges.
    pub edges: Vec<Edge>,
    groups: Vec<Group>,

    pub layer: [Vec<State>; 12],
    /// incoming and outgoing moves (loops omitted).
    pub incoming: Vec<Vec<Move>>,
    pub outgoing: Vec<Vec<Move>>,

    /// Edge indices for one ray challenge (left / right).
    pub challenge: Vec<[Vec<usize>; 2]>,
}

/// Sorted within groups by decreasing death (equality with
/// job base stamp counts as dead, per RWL).
#[derive(Clone, Copy)]
pub(super) struct Edge {
    y: u16,
    z: u16,
    group: u32,
    death: u32,
    root: u32,
}

impl Edge {
    pub fn rays(self) -> (Y, Y) {
        (self.y as Y, self.z as Y)
    }
    pub fn step(self, k: Phase) -> Move {
        Move { g: self.group, k: k as u8 }
    }
    pub fn gone(self, t: Stamp) -> bool {
        (self.death as Stamp) <= t
    }
    pub fn root(self, t: Stamp) -> bool {
        (self.root as Stamp) < t
    }
}

struct Group {
    way: Way,
    start: usize,
    end: usize,
}

#[derive(Clone, Copy)]
pub(super) struct Move {
    g: u32,
    k: u8,
}
impl Move {
    pub fn k(self) -> Phase {
        self.k as Phase
    }
}

impl Map {
    pub fn edges(&self, m: Move) -> std::ops::Range<usize> {
        let g = &self.groups[m.g as usize];
        g.start..g.end
    }

    pub fn ends(&self, m: Move) -> (State, State) {
        let w = self.groups[m.g as usize].way;
        (w.src(m.k()), w.dst(m.k()))
    }

    pub fn allows(&self, m: Move, anchor_end: bool) -> bool {
        let end = self.groups[m.g as usize].way.end;
        match (anchor_end, end) {
            (false, false) => true,
            (false, true) => m.k() == POST,
            (true, false) => m.k() == PRE,
            (true, true) => m.k() == EQ,
        }
    }

    pub fn states(&self) -> usize {
        2 * self.base.len()
    }
    pub fn layer(&self, v: State) -> Layer {
        (self.base[v / 2] >> 16) * 2 + v % 2
    }

    /// E replay over one solver log per process.
    pub fn get(sp: usize, l: &Local) -> &'static Self {
        static CACHE: OnceLock<Vec<OnceLock<Map>>> = OnceLock::new();
        let v = CACHE.get_or_init(|| (0..book().sp.len()).map(|_| OnceLock::new()).collect());
        v[sp].get_or_init(|| Self::build(sp, l))
    }

    fn build(sp: usize, l: &Local) -> Self {
        let adj = adjacency();
        let range = &adj.spine[sp];
        let start = range.start;
        let ray = &adj.rays[range.clone()];
        let t = book().sp[sp].map(|p| p.t);
        let sig: Vec<_> =
            ray.iter().map(|&r| [walk::sig(t, r, false), walk::sig(t, r, true)]).collect();

        let mut base = vec![];
        let mut ids = HashMap::new();
        let mut id = |c| {
            *ids.entry(c).or_insert_with(|| {
                base.push(c);
                base.len() - 1
            })
        };
        let mut index = HashMap::new();
        let mut ways = vec![];
        let mut edges = vec![];
        let death = l.death.unwrap();

        for (y, r) in ray.iter().enumerate() {
            let i = start + y;
            let end = r.end();
            let h = (r.slot() + 5) % 6;
            let hs = [h, if end { r.slot() } else { h }];
            for &j in &adj.right[i] {
                let z = j - start;
                let [a, b] = from_fn(|s| id(walk::base(sig[y][s], sig[z][s], hs[s])));
                let group = *index.entry((a, b, end)).or_insert_with(|| {
                    ways.push(Way { a, b, end, vital: false });
                    u32::try_from(ways.len() - 1).unwrap()
                });
                let root =
                    l.archive.root_death(j, 10, i).map_or(u32::MAX, |t| u32::try_from(t).unwrap());
                edges.push(Edge {
                    group,
                    root,
                    y: short(y),
                    z: short(z),
                    death: u32::try_from(death[i].min(death[j])).unwrap(),
                });
            }
        }
        edges.sort_by_key(|e| (e.group, Reverse(e.death)));

        let n = base.len() * 2;
        let mut map = Map {
            start,
            ray,
            t,
            base,
            ids,
            edges,
            groups: vec![],
            layer: Default::default(),
            incoming: vec![vec![]; n],
            outgoing: vec![vec![]; n],
            challenge: vec![Default::default(); ray.len()],
        };
        for v in 0..n {
            let c = map.layer(v);
            map.layer[c].push(v);
        }
        let mut pos = 0;
        for (g, way) in ways.into_iter().enumerate() {
            let start = pos;
            while let Some(e) = map.edges.get(pos) {
                if e.group as usize != g {
                    break;
                }
                let (y, z) = e.rays();
                map.challenge[y][0].push(pos);
                map.challenge[z][1].push(pos);
                pos += 1;
            }
            map.groups.push(Group { way, start, end: pos });
            for k in 0..3 {
                let m = Move { g: g as u32, k };
                let (a, b) = map.ends(m);
                if a != b && (map.allows(m, false) || map.allows(m, true)) {
                    map.incoming[b].push(m);
                    map.outgoing[a].push(m);
                }
            }
        }
        map
    }
}
