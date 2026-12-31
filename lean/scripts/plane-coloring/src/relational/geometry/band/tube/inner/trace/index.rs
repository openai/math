//! Target index on raw shots.

use super::*;
use std::cell::OnceCell;

#[derive(Default)]
pub struct List {
    pub words: Vec<(I, u64)>,
    pub count: I,
}

impl List {
    fn add(&mut self, y: I) {
        if self.words.last().is_none_or(|t| t.0 != y / 64) {
            self.words.push((y / 64, 0));
        }
        self.words.last_mut().unwrap().1 |= 1 << (y % 64);
        self.count += 1;
    }
    pub fn meets(&self, m: &Bits) -> bool {
        self.words.iter().any(|&(i, w)| m.0[i] & w != 0)
    }
}

type ByPipe = Vec<List>;

pub struct Index<'a> {
    g: &'a Grid<'a>,
    cells: [List; 24],
    pipes: [OnceCell<ByPipe>; 4],
    marks: HashMap<(I, I, I), List>,
    via: Vec<OnceCell<Vec<List>>>,
    exits: [OnceCell<HashMap<arc_consistency::Key, List>>; 2],
}

impl<'a> Index<'a> {
    pub fn new(g: &'a Grid<'a>) -> Self {
        let mut cells: [List; 24] = Default::default();
        for (y, x) in g.w.xs.iter().enumerate() {
            cells[x.z as I].add(y);
        }
        Self {
            g,
            cells,
            pipes: Default::default(),
            marks: HashMap::new(),
            via: vec_n(g.w.via.len(), |_| OnceCell::new()),
            exits: Default::default(),
        }
    }

    pub fn exits(&self, side: I, k: arc_consistency::Key) -> &List {
        static EMPTY: List = List { words: Vec::new(), count: 0 };
        self.exits[side]
            .get_or_init(|| {
                let mut h = HashMap::new();
                for (y, x) in self.g.w.xs.iter().enumerate() {
                    let q = arc_consistency::signature(&self.g.w, x, 1 - side);
                    if q != arc_consistency::signature(&self.g.w, x, side) {
                        h.entry(q).or_insert_with(List::default).add(y);
                    }
                }
                h
            })
            .get(&k)
            .unwrap_or(&EMPTY)
    }

    pub fn via(&self, (h, q): Vote) -> &List {
        &self.via[h].get_or_init(|| {
            let mut v =
                vec_n(self.g.s.lanes[&self.g.d.arcs()[h].id].ids.len(), |_| List::default());
            for (y, &q) in self.g.w.via[h].iter().enumerate() {
                v[q as I].add(y);
            }
            v
        })[q]
    }

    pub fn target(&mut self, b: &Base, need: Need) -> &List {
        let (u, j) = match need {
            Need::Cell(z) => return &self.cells[z],
            Need::Mark(u, j) => (u, j),
        };
        let i = b[u].unwrap();
        let g = self.g;
        self.marks.entry((u, i, j)).or_insert_with(|| {
            let p = g.d.dom[u][i];
            let v = &g.s.vertices[&p.i];
            let f = &ty(v.t).perm[p.g.0];
            let by = self.pipes[u].get_or_init(|| {
                let mut by = vec_n(f.len(), |_| List::default());
                for (y, x) in g.w.xs.iter().enumerate() {
                    by[x.p[u] as I].add(y);
                }
                by
            });
            let mut m = Bits::new(g.w.xs.len());
            let mut count = 0;
            for (l, &q) in by.iter().zip(f) {
                if v.dot[q] >> j & 1 == 0 {
                    continue;
                }
                for &(i, w) in &l.words {
                    m.0[i] |= w;
                }
                count += l.count;
            }
            List { count, words: m.0.into_iter().enumerate().filter(|t| t.1 != 0).collect() }
        })
    }
}
