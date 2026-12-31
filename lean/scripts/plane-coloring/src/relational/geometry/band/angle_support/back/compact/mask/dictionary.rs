//! Blocker mask dictionary.
//!
//! For each claim we store a family of masks, one per proof token.
//! Mask representation: shared shape; per zone a set ID; per chunk
//! of ray positions a bitmap. Positions may identify rays (if the
//! refinement pass here didn't distinguish them). Empty shape and
//! empty set have ID 0.
//!
//! Encode also which child masks justify a cumulative exclusion.

use super::*;
use forest::{Forest, Patch};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Kind {
    Mask,
    Forest,
    Unary,
    Pair,
    Shot,
    Local,
}
impl Kind {
    pub const ALL: [Self; 6] =
        [Self::Mask, Self::Forest, Self::Unary, Self::Pair, Self::Shot, Self::Local];
    fn patch(p: Patch) -> Self {
        match p {
            Patch::Unary(_) => Self::Unary,
            Patch::Pair(..) => Self::Pair,
            Patch::Ray(_) => Self::Shot,
        }
    }
}

pub(super) struct Claims {
    pub mask: Mask,
    pub sets: [Family; 6],
    pub raw: Tm,
}

#[derive(Clone)]
pub(super) struct Family {
    pub head: Table, // link + rank
    pub side: Table,
    pub shape: Table,
    pub children: Vec<(Kind, Table)>, // child token; sentinel out-of-bounds
}

struct Terminal {
    /// Dense sparse rows for each terminal family.
    head: Vec<(Bv, usize, u32)>,
    bits: Vec<Vec<u32>>,
}

impl Terminal {
    fn new() -> Self {
        Self { head: vec![], bits: vec![] }
    }

    fn add(&mut self, bits: Vec<u32>, key: impl FnOnce() -> (Bv, usize, u32)) -> Option<usize> {
        if bits.is_empty() {
            return None;
        }
        self.head.push(key());
        self.bits.push(bits);
        Some(self.bits.len() - 1)
    }

    /// Return mapping from token or node to this terminal row.
    fn make(f: &Forest, k: Kind) -> (Self, Vec<Option<usize>>) {
        let mut rows = vec![];
        let mut t = Terminal::new();
        if k == Kind::Local {
            // Token zero dummy, real rows in f.tokens
            rows.push(None);
            for u in &f.tokens {
                rows.push(t.add(u.misc.clone(), || (u.key.clone(), 0, u.rank)));
            }
            return (t, rows);
        }
        let mut index = BTreeMap::new();
        for (sp, lane) in adjacency().spine.iter().enumerate() {
            for y in lane.clone().filter(|&y| f.use_y[y]) {
                let Ray { d, q, .. } = adjacency().rays[y];
                for r in 0..2 {
                    let p = match k {
                        Kind::Unary => Patch::Unary(q[r] as u16),
                        Kind::Pair => Patch::Pair(d as u8, q[r] as u16),
                        Kind::Shot => Patch::Ray(y as u32),
                        _ => unreachable!(),
                    };
                    index.entry((sp, r, p)).or_insert_with(Vec::new).push(y as u32);
                }
            }
        }

        for n in &f.nodes {
            let (sp, r) = (n.strand.sp, n.strand.end);
            let mut bits = vec![];
            for &patch in &n.patches {
                if Kind::patch(patch) == k {
                    bits.extend_from_slice(&index[&(sp, r, patch)]);
                }
            }
            rows.push(t.add(bits, || (n.key(), r, n.rank())));
        }
        (t, rows)
    }
}

struct Positions {
    pos: Vec<usize>,
    width: usize,
}

impl Positions {
    /// Refine blocks by terminal mask membership. Empty class → 0.
    fn make<'a>(rows: impl Iterator<Item = &'a Vec<u32>>) -> Self {
        let adj = adjacency();
        let mut pos = vec![0usize; adj.rays.len()];
        let mut size = vec![adj.rays.len() + 1];
        let mut count = vec![0];
        let mut dest = vec![0usize];
        let mut touched = vec![];
        for bits in rows {
            for &y in bits {
                let id = pos[y as usize];
                if count[id] == 0 {
                    touched.push(id);
                }
                count[id] += 1;
            }
            for id in touched.drain(..) {
                let n = count[id];
                if n == size[id] {
                    dest[id] = id;
                } else {
                    size[id] -= n;
                    dest[id] = size.len();
                    size.push(n);
                    dest.push(0);
                    count.push(0);
                }
                count[id] = 0;
            }
            for &y in bits {
                let p = &mut pos[y as usize];
                *p = dest[*p];
            }
        }
        let mut max = 0usize;
        for lane in &adj.spine {
            let mut zones: [HashMap<usize, usize>; 1 << Z] = Default::default();
            for y in lane.clone() {
                if pos[y] == 0 {
                    continue;
                }
                let zs = &mut zones[adj.rays[y].d];
                let n = zs.len() + 1;
                pos[y] = *zs.entry(pos[y]).or_insert(n);
                max = max.max(pos[y]);
            }
        }
        eprintln!("{NAME} positions up to {max} ({} blocks)", size.len());
        Self { pos, width: bits(max).max(BITS) }
    }
}

struct Dict<T> {
    index: HashMap<Rc<T>, usize>,
    sets: Vec<Rc<T>>,
}
impl<T: Eq + std::hash::Hash> Dict<T> {
    fn add(&mut self, x: T) -> usize {
        if let Some(&id) = self.index.get(&x) {
            return id;
        }
        let id = self.sets.len();
        let x = Rc::new(x);
        self.sets.push(x.clone());
        self.index.insert(x, id);
        id
    }
    fn new(zero: T) -> Self {
        let mut t = Self { index: HashMap::new(), sets: vec![] };
        t.add(zero);
        t
    }
    fn width(&self) -> usize {
        bits(self.sets.len() - 1)
    }
}

struct Store {
    pos: Positions,
    chunks: usize,
    masks: Dict<Vec<u64>>,
    shapes: Dict<[usize; 1 << Z]>,
}
impl Store {
    fn new(pos: Positions) -> Self {
        let chunks = 1 << (pos.width - BITS);
        Self { pos, chunks, masks: Dict::new(vec![0; chunks]), shapes: Dict::new([0; 1 << Z]) }
    }
    fn shape(&mut self, bits: &[u32]) -> usize {
        let mut sets: [Vec<u64>; 1 << Z] = Default::default();
        for &y in bits {
            let y = y as usize;
            let z = adjacency().rays[y].d;
            if sets[z].is_empty() {
                sets[z] = vec![0; self.chunks];
            }
            let p = self.pos.pos[y];
            sets[z][p / 64] |= 1u64 << (p % 64);
        }
        let ids = sets.map(|w| if w.is_empty() { 0 } else { self.masks.add(w) });
        self.shapes.add(ids)
    }

    fn union(&mut self, shapes: &[usize]) -> usize {
        let ids = std::array::from_fn(|z| {
            let src = || shapes.iter().map(|&i| self.shapes.sets[i][z]).filter(|&j| j > 0);
            let first = src().next().unwrap_or(0);
            if src().all(|j| j == first) {
                return first;
            }
            let mut out = vec![0; self.chunks];
            for id in src() {
                for (b, a) in out.iter_mut().zip(self.masks.sets[id].iter()) {
                    *b |= *a;
                }
            }
            self.masks.add(out)
        });
        self.shapes.add(ids)
    }
    fn seal(self, rw: usize, head: Table, shape: Table, zone: Tm) -> Data {
        eprintln!(
            "{NAME} {} shapes {} zone masks × {} chunks",
            self.shapes.sets.len(),
            self.masks.sets.len(),
            self.chunks
        );
        let position = ints(self.pos.width, self.pos.pos.len(), |i| self.pos.pos[i]);
        let ids = ints(self.masks.width(), self.shapes.sets.len() << Z, |i| {
            self.shapes.sets[i >> Z][i % (1 << Z)]
        });
        let words = ints(64, self.chunks * self.masks.sets.len(), |i| {
            self.masks.sets[i / self.chunks][i % self.chunks] as usize
        });
        Data { rw, head, shape, zone, position, ids, words }
    }
}

fn ints(w: usize, n: usize, f: impl Fn(usize) -> usize) -> Table {
    Table::lit(Column::from_fn(w, n, |i| Bv::new(w, f(i))))
}

#[derive(Default)]
struct Rows {
    head: Vec<(Bv, usize, u32)>,
    shapes: Vec<usize>,
    children: Vec<(Kind, Vec<Option<usize>>)>,
}

pub(super) fn compile(rw: usize, i: &Instance, f: Forest, m: Mask) -> Claims {
    assert_eq!(BITS, 6);
    let terms =
        [Kind::Unary, Kind::Pair, Kind::Shot, Kind::Local].map(|k| (k, Terminal::make(&f, k)));
    let pos = Positions::make(terms.iter().flat_map(|(_, (t, _))| &t.bits));
    let mut store = Store::new(pos);
    let mut rows: [Rows; 6] = Default::default();
    for (k, (t, ids)) in terms {
        eprintln!(
            "{NAME} terminal {} rows {}, {} rays",
            k as usize,
            t.bits.len(),
            t.bits.iter().map(|b| b.len()).sum::<usize>()
        );
        rows[k as usize].head = t.head;
        rows[k as usize].shapes = t.bits.into_iter().map(|b| store.shape(&b)).collect();
        let base = if k == Kind::Local { Kind::Mask } else { Kind::Forest };
        rows[base as usize].children.push((k, ids));
    }
    {
        let nodes = &mut rows[Kind::Forest as usize];
        nodes.children.push((Kind::Forest, f.nodes.iter().map(|n| n.parent).collect()));
        nodes.head = f.nodes.into_iter().map(|n| (n.key(), 0, n.rank())).collect();

        let mask = &mut rows[Kind::Mask as usize];
        for r in 0..2 {
            mask.children.push((
                Kind::Forest,
                std::iter::once(None).chain(f.tokens.iter().map(|t| t.ends[r])).collect(),
            ));
        }
        mask.head.push((Bv::zero(K), 0, 0));
        mask.head.extend(f.tokens.into_iter().map(|t| (t.key, 0, t.rank)));
    }
    for k in [Kind::Forest, Kind::Mask] {
        let s = k as usize;
        for j in 0..rows[s].head.len() {
            let ids: Vec<_> = rows[s]
                .children
                .iter()
                .filter_map(|(k, refs)| refs[j].map(|q| rows[*k as usize].shapes[q]))
                .collect();
            rows[s].shapes.push(store.union(&ids));
        }
    }

    let sets = rows.each_ref().map(|r| {
        let n = r.head.len();
        Family {
            head: Table::lit(Column::from_fn(K + rw, n, |j| {
                r.head[j].0.app(&Bv::new(rw, r.head[j].2 as usize))
            })),
            side: ints(1, n, |j| r.head[j].1),
            shape: ints(store.shapes.width(), n, |j| r.shapes[j]),
            children: r
                .children
                .iter()
                .map(|(k, ids)| {
                    let size = rows[*k as usize].head.len();
                    (*k, ints(bits(size), n, |j| ids[j].unwrap_or(size)))
                })
                .collect(),
        }
    });
    let base = &sets[Kind::Mask as usize];
    let zone = i.scalars["E.zone"].at(&[Tm::zero(K), Tm::var(Y, 0)]).resize(Z);
    let data = store.seal(rw, base.head, base.shape, zone);
    assert!(m.0.set(data).is_ok());

    Claims { mask: m, sets, raw: i.scalars["Raw.q"].body }
}
