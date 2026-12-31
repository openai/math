//! Retrograde slicing of arc losses.
//!
//! Uses explicit gap masks for each potential response ray. Only
//! demanded tokens are processed. Probe blockers batched and deduped,
//! sending demand to negative memos.
//!
//! Split search by a leader endpoint (`Request.a`). After matching the
//! response key, group rays by zone and leader pipe, and probe blockers
//! common to the group. In particular, for each group not ruled out by root
//! Sym and static leader compatibility, demand the corresponding leader
//! node loss if it exists (then the node dyad from pivot to that pipe).
//! Does extra work when there are no compatible followers, but this strategy
//! can allow earlier pruning in a factored proof on compact demand.

use super::*;
use std::cell::OnceCell;

pub(super) fn register(p: &mut Pack, i: &Instance) {
    let cfg = Config {
        read: Syntax::new(i),
        tree: i.args.tables["treeMasks"],
        sp: i.scalars["AC.sp"].body,
        ok: i.scalars["AC.ok"].body,
        value: i.scalars["AC.value"].body,
        fits: i.scalars["AC.fits"].body,
    };
    let cache = OnceCell::new();
    p.custom(LOSS, move |p, b, xs| {
        let r = cache.get_or_init(|| BackwardPass::new(&p.build(LOSS), &cfg));
        r.expand(p, b.rank.to_usize(), xs)
    });
}

struct Config {
    read: Syntax,
    tree: crate::relational_algebra::Table,
    sp: Tm,
    ok: Tm,
    value: Tm,
    fits: Tm,
}

struct BackwardPass {
    // Loss row reader.
    read: Program,
    // Response masks, witness index.
    fits: Vec<[u16; 16]>,
    hits: Vec<Vec<I>>,
    values: HashMap<(I, I, I), Vec<u32>>,
    pair: [Vec<Vec<u16>>; 4],
}

impl BackwardPass {
    fn new(b: &crate::band_claims::Builder, c: &Config) -> Self {
        // Preindex hit and value, compute static gap masks.
        let tree = c.tree.data();
        let mut hits = vec![vec![]; tree.len() / 1024];
        for j in 0..tree.len() {
            if tree.word(j, 0) != 0 {
                hits[j / 1024].push(j % 1024);
            }
        }

        let mut values: HashMap<_, Vec<u32>> = HashMap::new();
        let ys = Column::from_fn(Y, rays().len(), |j| Bv::new(Y, j));
        for m in 0..6 {
            let y = Tm::var(Y, 0);
            let args = [Tm::nat(MODE, m), y];
            let mut sub = crate::band_claims::sub(&args);
            let cols = Program::new(&[y], &[sub(c.ok), c.sp, sub(c.value)]).eval(ys.len(), &[&ys]);
            for j in 0..ys.len() {
                if cols[0].word(j, 0) != 0 {
                    values
                        .entry((cols[1].word(j, 0) as I, m, cols[2].word(j, 0) as I))
                        .or_default()
                        .push(small(j));
                }
            }
        }

        let n = 1 << 16;
        let x = Tm::var(16, 0);
        let t = crate::band_claims::sub(&[
            x.extract(13, 3),
            x.extract(12, 1),
            x.extract(8, 4),
            x.extract(4, 4),
            x.resize(4),
        ])(c.fits);
        let col =
            &Program::new(&[x], &[t]).eval(n, &[&Column::from_fn(16, n, |j| Bv::new(16, j))])[0];
        let mut fits = vec![[0; 16]; 256];
        for j in 0..n {
            fits[j >> 8][j >> 4 & 15] |= (col.word(j, 0) as u16) << (j & 15);
        }

        let pair = from_fn(|t| {
            let ps = &source().pair[t];
            ps.iter()
                .map(|qs| {
                    let mut v = vec![0; ps.len()];
                    for d in 0..12 {
                        for q in qs[d].iter() {
                            v[q] |= 1 << d;
                        }
                    }
                    v
                })
                .collect()
        });

        let crate::relational_algebra::Node::Eq(l, r) = b.claim().guard.node() else {
            unreachable!()
        };
        let Attr { k, x, mode, twice, query, .. } =
            c.read.attr(if l == b.key() { r } else { l }, b.calls()[0].play);
        let read = Program::new(&[b.ix()], &[k, x, mode, twice, query]);
        Self { read, fits, hits, values, pair }
    }

    fn keys(&self, r: &Request, mut visit: impl FnMut(Tag)) {
        let mut key = |k| visit(((r.l.sp, r.mode, k), r.a));
        let q = r.q;
        if q & 1 != 0 {
            let mask = (q >> 1) & ((1 << 24) - 1);
            let t = q >> 37 & 3;
            let g = G(q >> 39).inv();
            for &u in &self.hits[mask] {
                key(g.p(t, u) | (t << 10));
            }
        } else {
            key((q >> 25) & 4095);
        }
    }

    fn expand(&self, p: &Pack, s: I, xs: &Column) -> Vec<(String, Column)> {
        let mut asks = Calls::new(p, s.saturating_sub(1));
        let c = self.read.eval(xs.len(), &[xs]);
        let rows: Vec<_> = (0..xs.len())
            .map(|i| {
                let k = c[0].word(i, 0) as u128 | (c[0].word(i, 1) as u128) << 64;
                let l = L::unpack(k);
                let mode = c[2].word(i, 0) as I;
                let a = if mode >= 4 { mode & 1 } else { (l.p[0].i < 4) as I };
                Request {
                    l,
                    x: c[1].word(i, 0) as I,
                    mode,
                    b: c[3].word(i, 0) as I,
                    q: c[4].word(i, 0) as I,
                    a,
                }
            })
            .collect();
        assert!(s > 0);
        let groups = self.group(&mut asks, &rows);
        for chunk in rows.chunks(1 << 12) {
            self.process(&mut asks, &groups, chunk);
        }
        // Fixed order.
        asks.0
            .into_iter()
            .filter_map(|(n, q)| (q.yes.len() != 0).then_some((n.into(), q.yes)))
            .collect()
    }

    /// Demand root losses on all relevant response keys (even when
    /// they will turn out not to have compatible dyads).
    fn group(&self, asks: &mut Calls, rows: &[Request]) -> Groups {
        let mut needed = std::collections::HashSet::new();
        for r in rows {
            self.keys(r, |tag| {
                needed.insert(tag);
            });
        }
        let mut tags: Vec<_> =
            needed.into_iter().filter(|t| self.values.contains_key(&t.0)).collect();
        tags.sort_unstable();

        let root = asks.0.get_mut(NEG).unwrap();
        let mut qs = vec![];
        for &(key, _) in &tags {
            let l = L::root(key.0);
            for &y in &self.values[&key] {
                qs.push(sym_key(l, y));
            }
        }
        root.run(&qs);

        let mut it = qs.iter();
        let atlas = rays();
        let mut head = vec![];
        let mut data = vec![];
        let mut index = HashMap::new();
        for tag in tags {
            let i = data.len();
            data.extend(
                self.values[&tag.0].iter().copied().filter(|_| !root.cache[it.next().unwrap()]),
            );
            if data.len() == i {
                continue;
            }
            let uv = |y: u32| {
                let v = atlas[y as I];
                (v.q[tag.1], v.d)
            };
            data[i..].sort_by_key(|&y| uv(y));
            let start = head.len();
            let mut j = i;
            for group in data[i..].chunk_by(|&x, &y| uv(x) == uv(y)) {
                head.push(j..j + group.len());
                j += group.len();
            }
            index.insert(tag, start..head.len());
        }
        Groups { index, head, data }
    }

    fn process(&self, asks: &mut Calls, g: &Groups, rows: &[Request]) {
        let mut leader = vec![];
        let atlas = rays();
        let follower = |r: &Request| {
            let b = r.a ^ 1;
            let x = atlas[r.x];
            &self.pair[r.ty(b)][x.q[b]]
        };
        let follow = |r: &Request, y: u32| follower(r)[atlas[y as I].q[r.a ^ 1]];

        let trim = |c: &mut Cand| {
            let r = &rows[c.i as I];
            c.mask &= g.list(c.extra).iter().fold(0, |s, &y| s | follow(r, y));
            c.mask != 0
        };
        for (i, r) in rows.iter().enumerate() {
            let x = atlas[r.x];
            let fit = &self.fits[(r.mode * 2 + r.b) * 16 + x.d];
            let p = &self.pair[r.ty(r.a)][x.q[r.a]];
            self.keys(r, |tag| {
                if let Some(j) = g.index.get(&tag) {
                    for j in j.clone() {
                        let y = g.data[g.head[j].start];
                        let v = atlas[y as I];
                        let mask = fit[v.d] & p[v.q[r.a]];
                        if mask != 0 {
                            leader.push(Cand { i: small(i), y, mask, extra: small(j) });
                        }
                    }
                }
            });
        }

        asks.node(rows, &mut leader, 0);
        leader.retain_mut(trim);
        asks.dyad(rows, &mut leader, 0);

        let mut rays = vec![];
        for c in leader {
            let r = &rows[c.i as I];
            for &y in g.list(c.extra) {
                let mask = c.mask & follow(r, y);
                if mask != 0 {
                    rays.push(Cand { y, mask, ..c });
                }
            }
        }
        asks.node(rows, &mut rays, 1);
        asks.dyad(rows, &mut rays, 1);
        for a in 0..2 {
            asks.check(rows, &mut rays, HALF[a], |r, y| sym_key(L::half(r.l.sp, a, r.l.p[a]), y));
        }
        asks.check(rows, &mut rays, NEG, |r, y| sym_key(r.l, y));
        asks.gap(rows, &mut rays, COARSE, |r, y| {
            let t = r.x | ((y as I) << (Y + GAP));
            (L::root(r.l.sp).pack() | (t as u128) << ENDS, ENDS + Y, ID)
        });

        if let Some(c) = rays.first() {
            let r = &rows[c.i as I];
            panic!(
                "unresolved arc response {:?} y={} mask={:x}, link {:x}",
                atlas[r.x],
                c.y,
                c.mask,
                r.l.pack()
            );
        }
    }
}

struct Request {
    l: L,
    x: I,
    mode: I,
    b: I,
    q: I,
    a: I,
}

impl Request {
    fn ty(&self, a: I) -> I {
        book().sp[self.l.sp][a].t
    }

    fn q(&self, a: I, x: I) -> I {
        let t = self.ty(a);
        self.l.p[a].g.p(t, x) | (t << 10)
    }
    fn both(&self, a: I, x: I, y: I) -> I {
        self.l.p[a].i | (self.q(a, x) << CTX) | (self.q(a, y) << (CTX + 12 + GAP))
    }
}

type Tag = ((I, I, I), I);
type Range = std::ops::Range<I>;

struct Groups {
    index: HashMap<Tag, Range>,
    head: Vec<Range>,
    data: Vec<u32>,
}
impl Groups {
    fn list(&self, j: u32) -> &[u32] {
        &self.data[self.head[j as I].clone()]
    }
}

struct Cand {
    i: u32,
    y: u32,
    mask: u16,
    extra: u32,
}

fn sym_key(l: L, y: u32) -> u128 {
    l.pack() | (y as u128) << LINK
}

struct Probe {
    valid: Program,
    cache: HashMap<u128, bool>,
    bound: u64,
    yes: Column,
}
impl Probe {
    fn new(c: &crate::band_claims::Claim, bound: I) -> Self {
        Self {
            valid: Program::new(&[c.ix()], &[c.valid]),
            cache: HashMap::new(),
            bound: bound as u64,
            yes: Column::new(c.ix_w),
        }
    }
    /// Batch lookup. Adds demand for every positive answer.
    fn run(&mut self, qs: &[u128]) {
        use std::collections::hash_map::Entry;
        let mut miss = vec![];
        let mut keys = Column::new(self.yes.w());
        let bound = Bv::new(RANK_W, self.bound as I);
        for &q in qs {
            if let Entry::Vacant(e) = self.cache.entry(q) {
                e.insert(false);
                miss.push(q);
                let w = keys.w() - RANK_W;
                let key = if w > 128 {
                    // E.Pair: cache omits gate bits at ENDS (zero for root).
                    assert_eq!(w, LINK + 2 * Y + GAP);
                    let l = q & ((1 << ENDS) - 1);
                    let k = Bv::from_fn(LINK, |i| (l >> (64 * i)) as u64);
                    Bv::new(w - LINK, (q >> ENDS) as I).app(&k)
                } else {
                    Bv::from_fn(w, |i| (q >> (64 * i)) as u64)
                };
                keys.push(&key.app(&bound));
            }
        }
        let col = &self.valid.eval(miss.len(), &[&keys])[0];
        for (j, q) in miss.iter().enumerate() {
            if col.word(j, 0) != 0 {
                *self.cache.get_mut(q).unwrap() = true;
                self.yes.push(&keys.get(j));
            }
        }
    }
}

struct Calls(std::collections::BTreeMap<&'static str, Probe>);

impl Calls {
    fn new(p: &Pack, bound: I) -> Self {
        Self(
            [NEG, HALF[0], HALF[1], DYAD, NODE, COARSE]
                .into_iter()
                .map(|n| (n, Probe::new(p.problem().claim(n), bound)))
                .collect(),
        )
    }

    fn node(&mut self, rows: &[Request], cs: &mut Vec<Cand>, side: I) {
        let atlas = rays();
        self.check(rows, cs, NODE, |r, y| {
            let a = r.a ^ side;
            let q = r.q(a, atlas[y as I].q[a]);
            (r.l.p[a].i | (q << CTX)) as u128
        });
        self.check(rows, cs, DYAD, |r, y| {
            let a = r.a ^ side;
            let v = atlas[y as I];
            let pivot = book().sp[r.l.sp][a].p;
            let d = r.l.p[a].g.gap(v.gap(a));
            (r.both(a, pivot, v.q[a]) | (d << (CTX + 12))) as u128
        });
    }

    fn dyad(&mut self, rows: &[Request], cs: &mut Vec<Cand>, side: I) {
        let atlas = rays();
        self.gap(rows, cs, DYAD, |r, y| {
            let a = r.a ^ side;
            let q = r.both(a, atlas[r.x].q[a], atlas[y as I].q[a]);
            (q as u128, CTX + 12, r.l.p[a].g)
        });
    }

    fn check(
        &mut self,
        rows: &[Request],
        cs: &mut Vec<Cand>,
        pred: &str,
        key: impl Fn(&Request, u32) -> u128,
    ) {
        let qs: Vec<_> = cs.iter().map(|c| key(&rows[c.i as I], c.y)).collect();
        let p = self.0.get_mut(pred).unwrap();
        p.run(&qs);
        let mut it = qs.iter();
        cs.retain(|_| !p.cache[it.next().unwrap()]);
    }

    fn gap(
        &mut self,
        rows: &[Request],
        cs: &mut Vec<Cand>,
        pred: &str,
        key: impl Fn(&Request, u32) -> (u128, I, G),
    ) {
        let mut qs = vec![];
        for c in cs.iter() {
            let (q, pos, g) = key(&rows[c.i as I], c.y);
            for d in bits(c.mask as u64) {
                qs.push(q | (g.gap(d) as u128) << pos);
            }
        }

        let p = self.0.get_mut(pred).unwrap();
        p.run(&qs);
        let mut it = qs.iter();
        cs.retain_mut(|c| {
            for d in bits(c.mask as u64) {
                if p.cache[it.next().unwrap()] {
                    c.mask ^= 1 << d;
                }
            }
            c.mask != 0
        });
    }
}
