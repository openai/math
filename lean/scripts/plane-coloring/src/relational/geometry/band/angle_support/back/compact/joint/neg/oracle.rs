//! Fast predictors of provable leg and adjacency blockers.
//!
//! Used to plan waiver bits. Return costs roughly tracking certificate
//! burden, lower better. The special score 255 means unavailable.
//! Proof generator does not rely on these guesses.

use super::*;

type Losses<const W: usize> = HashMap<[u64; W], u32>;

pub struct Oracle {
    tasks: Vec<Task>,
    mask: MaskData,
    sym: Losses<2>,
    pair: Losses<3>,
    port: Losses<1>,
    root: Losses<1>,
}

impl Oracle {
    pub fn new(ctx: &Context, b: &Builder, code: &Code) -> Self {
        assert_eq!(EDGE, 109);
        assert_eq!(SP, 7);
        assert_eq!(RAY, 18);
        assert_eq!(GAP, 4);
        let syms = code.syms.data();
        let ranks = code.ranks.data();
        Self {
            tasks: (0..code.n)
                .map(|i| {
                    let sym = syms.word(i, 0) as u128 | (syms.word(i, 1) as u128) << 64;
                    Task {
                        k: sym % (1 << EDGE),
                        x: (sym >> EDGE) as usize,
                        rank: u32::try_from(ranks.word(i, 0)).unwrap(),
                    }
                })
                .collect(),
            mask: MaskData::new(ctx.mask(), &syms, &ranks),
            sym: losses(ctx, Pred::Sym),
            pair: losses(ctx, Pred::Pair),
            port: losses(ctx, Pred::PortPair),
            root: roots(b),
        }
    }

    /// Leg x→y (or x→z); caller provides rays in spine and
    /// geometrically feasible slots, i.e. any other static blockers
    /// not needed.
    pub fn leg(&self, i: usize, d: usize, y: usize) -> u8 {
        let t = &self.tasks[i];
        let x = t.x;
        if d == 0 && x != y {
            return 0;
        }
        if self.mask.ban(i, y) {
            return 1;
        }
        let rays = &adjacency().rays;
        for s in 0..2 {
            let atlas = &source().pair[t.ty(s)];
            if !atlas[rays[x].q[s]][d].get(rays[y].q[s]) {
                return 3;
            }
        }
        let sym = t.k | (y as u128) << EDGE;
        if t.has(&self.sym, [sym as u64, (sym >> 64) as u64]) {
            return 20;
        }
        self.dyn_pair(t, x, d, y)
    }

    /// Adjacent pair z→y. Earlier directed pair, root and port bans.
    pub fn adj(&self, i: usize, y: usize, z: usize) -> u8 {
        self.dyn_pair(&self.tasks[i], z, 10, y)
    }

    fn dyn_pair(&self, t: &Task, x: usize, d: usize, y: usize) -> u8 {
        let triple = (x | d << RAY | y << (RAY + GAP)) as u64;
        if t.has(&self.root, [t.sp() as u64 | triple << SP]) {
            return 20;
        }
        let key = [t.k as u64, (t.k >> 64) as u64 | triple << (EDGE - 64), triple >> (128 - EDGE)];
        if t.has(&self.pair, key) {
            return 20;
        }
        for s in 0..2 {
            if t.has(&self.port, [t.port_pair(s, x, d, y)]) {
                return 20;
            }
        }
        255
    }
}

struct Task {
    k: u128,
    x: usize,
    rank: u32,
}

impl Task {
    fn sp(&self) -> usize {
        self.k as usize % (1 << SP)
    }

    fn ty(&self, s: usize) -> usize {
        book().sp[self.sp()][s].t
    }

    fn has<const W: usize>(&self, m: &Losses<W>, key: [u64; W]) -> bool {
        m.get(&key).is_some_and(|&r| r < self.rank)
    }

    /// Port-pair projection in E.pair_port. Transform both raw pipes
    /// and the gap into the port frame.
    fn port_pair(&self, s: usize, x: usize, d: usize, y: usize) -> u64 {
        let port = (self.k >> (SP + 35 * s)) as usize;
        let node = port % (1 << 24);
        let g = G(port >> 24 & 2047);
        let ty = self.ty(s);
        let pipe = |u: usize| ty << 10 | g.p(ty, adjacency().rays[u].q[s]);
        (node | pipe(x) << 24 | g.gap(d) << 36 | pipe(y) << 40) as u64
    }
}

fn losses<const W: usize>(ctx: &Context, pred: Pred) -> Losses<W> {
    let Some(g) = ctx.groups.get(&pred) else {
        return Losses::new();
    };
    let k = g.key.data();
    let r = g.rank.data();
    assert!(k.w() <= 64 * W);
    (0..k.len())
        .map(|j| {
            let key = std::array::from_fn(|s| k.word(j, s));
            (key, u32::try_from(r.word(j, 0)).unwrap())
        })
        .collect()
}

/// Recognize compact E.RootBan shape. Its guard compares (spine,
/// triple) to an expression only in claim index. Keys distinct or
/// shared rank, dynamic chooser succeeds on them.
fn roots(b: &Builder) -> Losses<1> {
    let Some(c) = b.problem().claims.get("E.RootBan") else {
        return Losses::new();
    };
    let crate::relational_algebra::Node::Eq(_, key) = c.guard.node() else {
        panic!("RootBan guard shape")
    };
    assert_eq!(key.w(), SP + RAY + GAP + RAY);

    let prog = crate::relational_algebra::Program::new(&[c.ix()], &[c.valid, key, c.rank]);
    let mut out = Losses::new();
    let batch = 1 << 18;
    let n = 1 << c.ix_w;
    for start in (0..n).step_by(batch) {
        let len = batch.min(n - start);
        let i = Column::from_fn(c.ix_w, len, |j| Bv::new(c.ix_w, start + j));
        let cols = prog.eval(len, &[&i]);
        for j in 0..len {
            if cols[0].word(j, 0) != 0 {
                let rank = u32::try_from(cols[2].word(j, 0)).unwrap();
                if let Some(r) = out.insert([cols[1].word(j, 0)], rank) {
                    assert_eq!(r, rank);
                }
            }
        }
    }
    out
}

const ZONE: usize = 4;

/// Materialized ban masks for tasks and zones.
struct MaskData {
    /// Per zone: column of mask IDs by task.
    ids: Vec<Column>,
    /// Per ray: zone, local position.
    rays: Vec<(usize, usize)>,
    /// Dense dictionary.
    chunks: usize,
    words: Column,
}

impl MaskData {
    fn ban(&self, i: usize, y: usize) -> bool {
        let (zone, pos) = self.rays[y];
        let id = self.ids[zone].word(i, 0) as usize;
        self.words.word(id * self.chunks + pos / 64, 0) >> (pos % 64) & 1 != 0
    }

    fn new(mask: mask::Mask, syms: &Column, ranks: &Column) -> Self {
        let sym = Tm::var(syms.w(), 0);
        let rank = Tm::var(ranks.w(), 1);
        let tok = mask.token(sym.resize(EDGE), rank);
        let ids = (0..1 << ZONE).map(|z| mask.id(tok, Tm::nat(ZONE, z))).collect::<Vec<_>>();
        let ids = crate::relational_algebra::Program::new(&[sym, rank], &ids)
            .eval(syms.len(), &[syms, ranks]);

        let n = adjacency().rays.len();
        let y = Tm::var(RAY, 0);
        let zone = mask.zone(y);
        assert_eq!(zone.w(), ZONE);
        let pos = mask.pos(y);
        let prog = crate::relational_algebra::Program::new(&[y], &[zone, pos]);
        let cols = prog.eval(n, &[&Column::from_fn(RAY, n, |j| Bv::new(RAY, j))]);
        let rays =
            (0..n).map(|j| (cols[0].word(j, 0) as usize, cols[1].word(j, 0) as usize)).collect();

        let iw = ids[0].w();
        let cw = mask.chunk(pos).w();
        assert_eq!(cw + 6, pos.w());
        let w = iw + cw;
        let n = 1 << w;
        let key = Tm::var(w, 0);
        let bitmap = mask.bitmap(key.extract(cw, iw), key.resize(cw));
        assert_eq!(bitmap.w(), 64);
        let words = crate::relational_algebra::Program::new(&[key], &[bitmap])
            .eval(n, &[&Column::from_fn(w, n, |j| Bv::new(w, j))])
            .pop()
            .unwrap();
        Self { ids, rays, chunks: 1 << cw, words }
    }
}
