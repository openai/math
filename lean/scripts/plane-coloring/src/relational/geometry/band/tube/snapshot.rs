//! Keep the stage inputs needed to replay each local job. When a step uses the global lane
//! state, log its reason separately.

use super::*;

pub struct Snap {
    pub epoch: I,
    pub open: Stamp,
    pub vertices: BTreeMap<I, Vertex>,
    pub lanes: BTreeMap<I, Lane>,
}
dump_impl!(Snap, epoch, open, vertices, lanes);

pub struct Vertex {
    pub t: I,
    pub marks: Vec<I>,
    pub dot: Vec<u32>,
    pub dyad: Option<Dyads>,
}
dump_impl!(Vertex, t, marks, dot, dyad);

pub struct Lane {
    pub gated: bool,
    pub rays: Vec<Ray>,
    pub ids: Vec<I>,
    pub h: [BTreeMap<I, (Port, Bits)>; 2],
    pub j: BTreeMap<I, ([Port; 2], Bits)>,
}
dump_impl!(Lane, gated, rays, ids, h, j);

/// Data for one square job. Frames taken from atlas at use.
pub struct Data {
    pub sq: I,
    pub dom: [Vec<Port>; 4],
    pub rows: Vec<Rows>, // one per q.arc
}
dump_impl!(Data, sq, dom, rows);

pub struct Rows {
    pub pin: pins::Pin,
    /// cyclic bar
    pub i: I,
    /// lane-side index of cyclic source
    pub swap: I,
    /// corner domain → H row (lane side order)
    pub h: [Vec<u32>; 2],
    /// pair of corner domain indices (cyclic order) → J row
    pub j: Vec<([u32; 2], u32)>,
}
dump_impl!(Rows, pin, i, swap, h, j);

pub type Inc = square::solve::Incidence;

pub fn swap(pair: [I; 2], r: I) -> [I; 2] {
    [pair[r], pair[r ^ 1]]
}

impl Data {
    pub fn arcs(&self) -> &'static [Inc] {
        square::solve::incidences(self.sq)
    }
    pub fn bars(&self) -> [Vec<I>; 4] {
        let mut v: [Vec<I>; 4] = Default::default();
        for (k, a) in self.rows.iter().enumerate() {
            v[a.i].push(k);
        }
        assert!(v.iter().all(|w| !w.is_empty()));
        v
    }
}

impl Snap {
    pub fn new(n: &Net, b: &square::Board) -> Self {
        Self {
            epoch: n.nodes.epoch,
            open: b.stamp,
            vertices: BTreeMap::new(),
            lanes: BTreeMap::new(),
        }
    }

    pub fn capture(&mut self, n: &Net, sq: I, q: &QScene, ac: bool, pin: bool) -> Data {
        assert!(q.ok.iter().flatten().all(|&x| x));
        for &p in q.dom.iter().flatten() {
            self.vertices.entry(p.i).or_insert_with(|| {
                let v = &n.nodes.vs[p.i];
                Vertex {
                    t: v.t,
                    marks: v.marks.clone(),
                    dot: v.dot.clone(),
                    dyad: ac.then(|| v.a.clone()),
                }
            });
        }

        let rows = q
            .arc
            .iter()
            .map(|a| {
                assert!(a.need);
                let l = &n.ls[a.id];
                let j = l.join.as_ref().unwrap();
                let t = self.lanes.entry(a.id).or_insert_with(|| Lane {
                    gated: j.want.is_some(),
                    rays: l.rays.clone(),
                    ids: l.ids.clone(),
                    h: Default::default(),
                    j: BTreeMap::new(),
                });
                for r in 0..2 {
                    for &h in &a.h[r] {
                        t.h[r].entry(h).or_insert_with(|| l.half[r][h].clone());
                    }
                }
                for &(_, h) in &a.j {
                    t.j.entry(h).or_insert_with(|| j.rows[h].clone());
                }

                let (i, r) = (0..4)
                    .flat_map(|i| [(i, 0), (i, 1)])
                    .find(|&(i, r)| swap(a.u, r) == ends(i))
                    .unwrap();
                Rows {
                    pin: pins::Pin::new(pin, a.x, l),
                    i,
                    swap: r,
                    h: from_fn(|s| a.h[s].iter().copied().map(small).collect()),
                    j: a.j.iter().map(|&(p, h)| (swap(p, r).map(small), small(h))).collect(),
                }
            })
            .collect();
        Data { sq, dom: q.dom.clone(), rows }
    }
}
