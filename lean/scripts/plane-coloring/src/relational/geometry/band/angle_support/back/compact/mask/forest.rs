//! Group missing-symbol demands by potential common blockers.
//!
//! A typical context records a link in one fixed spine, with ports
//! at the two ends. Each port consists of a node-context and a frame.
//! A port-level blocker works against `E.Sym` independently of the
//! other port or any gate. For instance, absence of a pair at this
//! node (with the pivot pipe in the specified frame) can rule out
//! a whole family of ray labels.
//!
//! Moreover such blockers propagate along a `Strand`: fixed spine,
//! endpoint and frame, varying node-context. A blocker found at
//! an ancestor at some rank also applies to descendants. We can
//! share masks by accumulating along this order.
//!
//! Here build an inheritance forest with parent edges to earlier
//! ancestors and place demands as high as possible. The same mask
//! inherits at each step. Shape, rank choices and placement are
//! heuristics, taking hints from lower ledger contents (post-seal).

use super::*;

pub(super) struct Forest {
    /// Sorted by link then rank; demand rows (no dummy).
    pub tokens: Vec<Token>,
    /// Strand nodes in topological order.
    pub nodes: Vec<Node>,
    /// Rays of interest.
    pub use_y: Vec<bool>,
}

pub(super) struct Token {
    pub key: Bv,
    pub rank: u32,
    pub ends: [Option<usize>; 2],
    /// Context-specific exclusions (cumulative over same link).
    pub misc: Vec<u32>,
}

pub(super) struct Node {
    at: At,
    pub strand: Strand,
    pub parent: Option<usize>,
    /// Local blockers.
    pub patches: Vec<Patch>,
}

type Ctx = u32;
const CTX: usize = 24;
const PORT: usize = 35;

/// Vertex in (context-tree x time).
#[derive(Copy, Clone, PartialEq, Eq, Hash)]
struct At {
    ctx: Ctx,
    t: u32,
}

#[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct Strand {
    pub sp: usize,
    pub end: usize,
    g: usize,
}

/// Unary and pair blockers use raw atlas coordinates;
/// `Pair` uses zone (determines the gap from pivot at either end).
#[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Patch {
    Unary(u16),
    Pair(u8, u16),
    Ray(u32),
}

impl Node {
    pub fn rank(&self) -> u32 {
        self.at.t
    }

    /// Link of this node (other port at root, no gate).
    pub fn key(&self) -> Bv {
        let Strand { sp, end, g } = self.strand;
        let port = |j: usize| {
            if j == end { self.at.ctx as usize | (g << CTX) } else { book().sp[sp][j].t }
        };
        Bv::pack(&[Bv::new(SP, sp), Bv::new(PORT, port(0)), Bv::new(PORT, port(1))]).resize(K)
    }
}

fn where_at(link: &Bv, t: u32, r: usize) -> (Strand, At) {
    let sp = link.resize(SP).to_usize();
    let p = SP + PORT * r;
    let g = link.extract(p + CTX, PORT - CTX).to_usize();
    let ctx = link.extract(p, CTX).to_usize() as Ctx;
    (Strand { sp, end: r, g }, At { ctx, t })
}

struct Tree(Vec<Vertex>);
struct Vertex {
    lo: u32,
    hi: u32,
    parent: Ctx,
    group: usize,
}

impl Tree {
    fn new(i: &Instance) -> Self {
        Self(
            i.args.tables["treeInfo"]
                .data()
                .iter()
                .map(|e| {
                    let field = |n| e.extract(12 + CTX * n, CTX).to_usize() as u32;
                    Vertex {
                        lo: field(0),
                        hi: field(1),
                        parent: field(3),
                        group: e.extract(2, 10).to_usize(),
                    }
                })
                .collect(),
        )
    }

    fn v(&self, i: Ctx) -> &Vertex {
        &self.0[i as usize]
    }

    fn covers(&self, a: Ctx, b: Ctx) -> bool {
        self.v(a).lo <= self.v(b).lo && self.v(b).lo <= self.v(a).hi
    }

    fn path(&self, c: Ctx) -> impl Iterator<Item = Ctx> + '_ {
        std::iter::successors(Some(c), |&i| {
            let p = self.v(i).parent;
            (p != i).then_some(p)
        })
    }
}

/// Inspect ledger guard (predicate key = decoded row) and rank.
/// A heuristic source only; if unavailable use local exclusions.
fn ledger(p: &Pack, name: &str, mut visit: impl FnMut(Bv, u32)) {
    let Some(c) = p.problem().claims.get(name) else { return };
    let crate::relational_algebra::Node::Eq(_, key) = c.guard.node() else { return };
    let crate::relational_algebra::Node::Ult(_, bound) = c.valid.node() else { return };
    let crate::relational_algebra::Node::Lit(len) = bound.node() else { return };
    let n = len.to_usize();
    let prog = crate::relational_algebra::Program::new(&[c.ix()], &[key, c.rank]);
    const B: usize = 65536;
    for lo in (0..n).step_by(B) {
        let m = B.min(n - lo);
        let data = prog.eval(m, &[&Column::from_fn(c.ix_w, m, |j| Bv::new(c.ix_w, lo + j))]);
        for (j, k) in data[0].iter().enumerate() {
            visit(k, data[1].word(j, 0) as u32);
        }
    }
}

/// Compact packet lookup, indexes local to contexts.
#[derive(Default)]
struct Losses {
    pipe: HashMap<usize, u32>,
    pair: HashMap<usize, u32>,
    ray: HashMap<usize, u32>,
}
fn dyad(p: usize, d: usize, q: usize) -> usize {
    (p | d << 10 | q << 14).min(q | neg(d) << 10 | p << 14)
}
fn shot(r: usize, g: usize, y: usize) -> usize {
    y | (g << Y) | (r << (Y + 11))
}

struct Guide<'a> {
    tree: &'a Tree,
    norm: Vec<usize>,
    losses: Vec<Losses>,
}

impl<'a> Guide<'a> {
    fn new(tree: &'a Tree, i: &Instance, p: &Pack) -> Self {
        let mut losses = (0..tree.0.len()).map(|_| Losses::default()).collect::<Vec<_>>();
        let put = |m: &mut HashMap<usize, u32>, key, t| {
            let q = m.entry(key).or_insert(t);
            *q = t.min(*q);
        };
        ledger(p, "N.Sym", |k, t| {
            let c = k.resize(CTX).to_usize();
            put(&mut losses[c].pipe, k.extract(CTX, 10).to_usize(), t);
        });
        ledger(p, "N.Pair", |k, t| {
            let c = k.resize(CTX).to_usize();
            put(
                &mut losses[c].pair,
                dyad(
                    k.extract(CTX, 10).to_usize(),
                    k.extract(CTX + 12, 4).to_usize(),
                    k.extract(CTX + 16, 10).to_usize(),
                ),
                t,
            );
        });
        ledger(p, "E.Sym", |k, t| {
            if k.extract(SP + PORT * 2, 32).to_usize() != 0 {
                return;
            }
            for r in 0..2 {
                let (_, other) = where_at(&k, t, 1 - r);
                if other.ctx >= 4 {
                    continue;
                }
                let (s, a) = where_at(&k, t, r);
                put(&mut losses[a.ctx as usize].ray, shot(r, s.g, k.extract(K, Y).to_usize()), t);
            }
        });
        let norm = i.args.tables["normTable"].data().iter().map(|v| v.to_usize()).collect();
        Self { tree, norm, losses }
    }

    fn lookup(&self, a: At, mut test: impl FnMut(&Losses, Ctx) -> Option<u32>) -> Option<At> {
        // Earliest; on ties prefer the shallower context.
        let mut best = a.t;
        let mut out = None;
        for c in self.tree.path(a.ctx) {
            if let Some(t) = test(&self.losses[c as usize], c) {
                if t <= best {
                    best = t;
                    out = Some(At { ctx: c, t });
                }
            }
        }
        out
    }

    fn classify(
        &self,
        ports: &[(Strand, At); 2],
        y: usize,
        caches: &mut [Cache; 2],
    ) -> Option<(usize, At, Patch)> {
        let ray = adjacency().rays[y];
        let v = ray.q;
        let node = [0, 1].map(|r| book().sp[ports[r].0.sp][r]);
        let pipe = |r: usize, q| G(ports[r].0.g).p(node[r].t, q);
        for r in 0..2 {
            let hit = caches[r].pipe.entry(v[r]).or_insert_with(|| {
                let q = pipe(r, v[r]);
                self.lookup(ports[r].1, |l, _| l.pipe.get(&q).copied())
            });
            if let Some(a) = *hit {
                return Some((r, a, Patch::Unary(v[r] as u16)));
            }
        }
        for r in 0..2 {
            let hit = caches[r].pair.entry(v[r] | ray.d << 10).or_insert_with(|| {
                let d = G(ports[r].0.g).gap(ray.gap(r));
                let dp = dyad(pipe(r, node[r].p), d, pipe(r, v[r]));
                self.lookup(ports[r].1, |l, _| l.pair.get(&dp).copied())
            });
            if let Some(a) = *hit {
                return Some((r, a, Patch::Pair(ray.d as u8, v[r] as u16)));
            }
        }
        for r in 0..2 {
            let hit = self.lookup(ports[r].1, |l, c| {
                let g = self.norm[self.tree.v(c).group * 2048 + ports[r].0.g];
                l.ray.get(&shot(r, g, y)).copied()
            });
            if let Some(a) = hit {
                return Some((r, a, Patch::Ray(y as u32)));
            }
        }
        None
    }
}

#[derive(Default)]
struct Cache {
    pipe: HashMap<usize, Option<At>>,
    pair: HashMap<usize, Option<At>>,
}

struct Leaf {
    requests: Vec<(At, Patch)>,
}

/// Leaves at token requests. We'll use the latest leaf at or
/// before a token even when no request there, keeping masks monotone.
fn leaves(
    f: &mut Forest,
    guide: &Guide,
    link: Bv,
    mut demands: Vec<(u32, u32)>,
    seeds: &mut BTreeMap<Strand, HashMap<At, Leaf>>,
) {
    // Keep each ray's earliest demand.
    demands.sort_unstable_by_key(|&(t, y)| (y, t));
    demands.dedup_by_key(|p| p.1);
    demands.sort_unstable();

    let mut misc = vec![];
    for batch in demands.chunk_by(|a, b| a.0 == b.0) {
        let rank = batch[0].0;
        let ports = [0, 1].map(|r| where_at(&link, rank, r));
        let mut caches = Default::default();
        for &(_, y) in batch {
            f.use_y[y as usize] = true;
            let Some((r, a, patch)) = guide.classify(&ports, y as usize, &mut caches) else {
                misc.push(y);
                continue;
            };
            let (s, b) = ports[r];
            seeds
                .entry(s)
                .or_default()
                .entry(b)
                .or_insert_with(|| Leaf { requests: vec![] })
                .requests
                .push((a, patch));
        }
        f.tokens.push(Token { key: link.clone(), rank, ends: [None, None], misc: misc.clone() });
    }
}

type Rows = HashMap<Ctx, Vec<usize>>;

/// Latest node at this context and not too late.
fn prev(rows: &Rows, nodes: &[Node], a: At) -> Option<usize> {
    let list = rows.get(&a.ctx)?;
    let k = list.partition_point(|&n| nodes[n].rank() <= a.t);
    Some(list[k.checked_sub(1)?])
}

/// Insert branch point nodes at lowest common ancestors. Rank by
/// minimum leaf deadline minus path length (saturating). Parent
/// stays within same context when a previous rank exists there;
/// otherwise choose closest earlier-time ancestor.
fn strand(tree: &Tree, s: Strand, nodes: &mut Vec<Node>, mut leaves: HashMap<At, Leaf>) -> Rows {
    struct Visit {
        child: Ctx,
        multiple: bool,
        t: u32,
        here: bool,
    }
    let mut visits = HashMap::new();
    for a in leaves.keys() {
        let (mut child, mut t) = (a.ctx, a.t);
        for c in tree.path(a.ctx) {
            let v = visits.entry(c).or_insert(Visit { child, multiple: false, t, here: false });
            v.t = v.t.min(t);
            v.here |= c == a.ctx;
            v.multiple |= child != v.child;
            child = c;
            t = t.saturating_sub(1);
        }
    }
    let mut ats: Vec<_> = leaves.keys().copied().collect();
    for (ctx, v) in visits {
        if v.multiple && !v.here {
            ats.push(At { ctx, t: v.t });
        }
    }
    // Ancestors have smaller context ids.
    ats.sort_unstable_by_key(|a| (a.ctx, a.t));

    let mut rows = Rows::new();
    for at in ats {
        let parent =
            at.t.checked_sub(1)
                .and_then(|t| tree.path(at.ctx).find_map(|ctx| prev(&rows, nodes, At { ctx, t })));
        let id = nodes.len();
        rows.entry(at.ctx).or_default().push(id);
        nodes.push(Node { at, strand: s, parent, patches: vec![] });

        if let Some(leaf) = leaves.remove(&at) {
            for (a, p) in leaf.requests {
                let mut n = id;
                while let Some(j) = nodes[n].parent {
                    if nodes[j].at.t < a.t || !tree.covers(a.ctx, nodes[j].at.ctx) {
                        break;
                    }
                    n = j;
                }
                nodes[n].patches.push(p);
            }
        }
    }
    rows
}

/// Contract empty inheritance nodes.
fn finish(f: &mut Forest) {
    let mut map = vec![];
    let mut counts = [0usize; 3];
    for mut node in std::mem::take(&mut f.nodes) {
        node.parent = node.parent.and_then(|j| map[j]);
        if node.patches.is_empty() {
            map.push(node.parent);
        } else {
            node.patches.sort_unstable();
            node.patches.dedup();
            node.patches.shrink_to_fit();
            for p in &node.patches {
                counts[match p {
                    Patch::Unary(_) => 0,
                    Patch::Pair(..) => 1,
                    Patch::Ray(_) => 2,
                }] += 1;
            }
            map.push(Some(f.nodes.len()));
            f.nodes.push(node);
        }
    }
    let mut misc = 0;
    for t in &mut f.tokens {
        misc += t.misc.len();
        t.ends = t.ends.map(|j| j.and_then(|j| map[j]));
    }
    eprintln!(
        "{NAME} {} tokens, {}/{} forest nodes, packets {counts:?}, misc {misc}",
        f.tokens.len(),
        f.nodes.len(),
        map.len()
    );
}

pub(super) fn build(p: &Pack, i: &Instance, groups: Vec<(Bv, Vec<(u32, u32)>)>) -> Forest {
    let mut f =
        Forest { tokens: vec![], nodes: vec![], use_y: vec![false; adjacency().rays.len()] };
    if groups.is_empty() {
        return f;
    }
    let tree = Tree::new(i);
    let guide = Guide::new(&tree, i, p);
    let mut seeds = BTreeMap::new();
    for (link, d) in groups {
        leaves(&mut f, &guide, link, d, &mut seeds);
    }
    drop(guide);

    let mut rows = BTreeMap::new();
    for (s, leaves) in seeds {
        rows.insert(s, strand(&tree, s, &mut f.nodes, leaves));
    }
    for t in &mut f.tokens {
        for r in 0..2 {
            let (s, a) = where_at(&t.key, t.rank, r);
            t.ends[r] = rows.get(&s).and_then(|rows| prev(rows, &f.nodes, a));
        }
    }
    finish(&mut f);
    f
}
