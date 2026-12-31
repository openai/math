//! Fixed layer of Joint reachability: rule out cut violations except at outlet
//! occurrences. See `certificate`.
//!
//! * `Potential` stores cut bits (phi): layer-wise constants with
//!   exceptions.
//! * Diagonal gaps anchor one of the two passing rays and are cheap.
//! * For other arcs we generate layers where both of the cut bits
//!   could have violating values. We pack many such layer queries
//!   together as masks (one bit per profile of queries), then the last
//!   join with the possible adjacent rays takes advantage of bit
//!   parallelism *in* each scalar (orthogonal to column vectorization).
//!
//! More concretely, within a bucket of AWL edges (common spine and
//! zone), an edge has four attributes: the before/after signatures
//! and the two ray ids. A layer query, or descriptor, comes with two
//! allow-lists (signatures) and two sets of stop marks (rays or
//! pipe projections). These four sets are common to its profile.
//! We're checking that every edge (unexpired) which
//! passes both allow-lists hits one of the stop-lists.
//!
//! The mask address of a descriptor is a block (of profiles) and a
//! bit index. Each profile has a bit in that block's mask for each
//! possible signature or ray, for each of the sides: tables of sets
//! stored "transposed". We store also unions of stops on each ray.
//! From RA's point of view there's no invariant
//! about assignment to profiles: we're just using the same address
//! repeatedly. For any descriptor, we prove the allow masks set that
//! bit (assuming an arc violating the cut), and the stop masks don't
//! (assuming it pays no outlets). So the last purely combinatorial
//! check completes the contradiction.
//!
//! Like all of Band this is just proof generation.

use super::*;
mod profiles;
use crate::joins::factor::{self, Engine, Rel, Step};
use crate::relational_rules::{Instance, What};
use std::array::from_fn;
use std::collections::{BTreeMap, BTreeSet};

const NAME: &str = "Cv.B";
const PRED: &str = "Cv.Arc";
const AWL: &str = "E.AWL";
const SIG: I = 16; // bits of a tone pair (on both passing rays)
const LAYER: I = 6; // cells: absolute and anchor-relative

fn bit(word: Tm, i: Tm) -> Tm {
    word.lshr(i).resize(1)
}

fn table(w: I, xs: &[I]) -> Table {
    Table::lit(Column::from_fn(w, xs.len(), |i| Bv::new(w, xs[i])))
}

#[derive(Clone, Copy)]
struct Potential {
    cut: Table,    // clause → cut
    slices: Table, // cut,layer → code and default bit
    flips: Table,  // code,signature pairs for exceptions
}

impl Potential {
    fn make(ir: &IR) -> (Self, Vec<Vec<I>>) {
        let mut cuts = BTreeMap::new();
        let mut codes: BTreeMap<Vec<I>, I> = BTreeMap::from([(vec![], 0)]);
        let mut cut = Vec::new();
        let mut slices = Vec::new();
        for c in &ir.clauses {
            let next = cuts.len();
            let id = *cuts.entry(&c.phi).or_insert(next);
            cut.push(id);
            if id != next {
                continue;
            }
            let mut cells = vec![Vec::new(); 1 << LAYER];
            for &x in &c.phi.1 {
                let x = x as I;
                cells[x >> SIG].push(x & ((1 << SIG) - 1));
            }
            for (i, mut cell) in cells.into_iter().enumerate() {
                cell.sort_unstable();
                let n = codes.len();
                let code = *codes.entry(cell).or_insert(n);
                slices.push(2 * code | ((c.phi.0 as I >> i) & 1));
            }
        }

        let w = crate::relational_algebra::bits(codes.len());
        let mut patterns = vec![Vec::new(); codes.len()];
        for (p, i) in codes {
            patterns[i] = p;
        }
        let mut flips = Vec::new();
        for (i, p) in patterns.iter().enumerate() {
            flips.extend(p.iter().map(|&s| (i << SIG) | s));
        }
        let this = Self {
            cut: table(crate::relational_algebra::bits(cuts.len()), &cut),
            slices: table(w + 1, &slices),
            flips: table(w + SIG, &flips),
        };
        (this, patterns)
    }

    fn slice(self, c: Tm, s: Tm) -> Tm {
        let layer = s.extract(SIG, LAYER);
        self.slices.row(self.cut.row(c).app(layer))
    }
    fn base(self, c: Tm, s: Tm) -> Tm {
        self.slice(c, s).resize(1)
    }
    fn code(self, c: Tm, s: Tm) -> Tm {
        let a = self.slice(c, s);
        a.extract(1, a.w() - 1)
    }
    fn active(code: Tm) -> Tm {
        code.eqb(Tm::zero(code.w())).not()
    }
    fn exception(self, code: Tm, sig: Tm) -> Tm {
        Self::active(code).and(self.flips.has(code.app(sig)))
    }
    fn flip(self, c: Tm, s: Tm) -> Tm {
        self.exception(self.code(c, s), s.resize(SIG))
    }
    fn phi(self, c: Tm, s: Tm) -> Tm {
        self.base(c, s).xor(self.flip(c, s))
    }
}

#[derive(Clone, Copy)]
struct Terms {
    c: Tm,
    stamp: Tm,
    sp: Tm,
    ray: [Tm; 2],
    h: [Tm; 2],     // gap codes to rays from anchor y
    state: [Tm; 2], // JKey before and after
    zone: Tm,
    anchor_zone: Tm,
    // stored tables
    pot: Potential,
    cl: Cl,
}

impl Terms {
    fn zero(self, i: I) -> Tm {
        self.h[i].eqb(Tm::zero(4))
    }
    fn outlet(self, i: I) -> Tm {
        self.cl.outlet(self.c, self.ray[i], self.h[i])
    }
    /// Non-seam violation wants cut bit true before, false after.
    fn oriented(self, i: I, b: Tm) -> Tm {
        if i == 0 { b } else { b.not() }
    }
    fn ok(self, i: I) -> Tm {
        self.oriented(i, self.pot.phi(self.c, self.state[i]))
    }
    fn violate(self) -> Tm {
        let (p, q) = (self.ok(0), self.ok(1));
        p.and(q).or(self.zero(0).and(p.or(q)))
    }
    fn base(self, i: I) -> Tm {
        self.oriented(i, self.pot.base(self.c, self.state[i]))
    }
    fn flip(self, i: I) -> Tm {
        self.pot.flip(self.c, self.state[i])
    }
    fn code(self, i: I) -> Tm {
        self.pot.code(self.c, self.state[i])
    }
    fn bucket(self) -> Tm {
        self.zone.app(self.sp)
    }
}

struct Support {
    patterns: Vec<Vec<I>>, // code → set of flipped signatures
    labels: profiles::Hints,
}

pub(super) fn register<'a>(
    p: &mut Pack<'a>,
    _k: &'a BandData,
    i: &'a Instance,
    cl: Cl,
    ir: &IR,
) -> impl Fn(Tm, Tm) -> Tm + Copy + 'static + use<> {
    let (pot, patterns) = Potential::make(ir);
    let k = p.schema().key(PRED);
    let ctx = k.resize(LINK);
    let sp = k.resize(SP);
    let y = k.extract(LINK, Y);
    let ray = [k.extract(LINK + Y, Y), k.extract(LINK + 2 * Y, Y)];
    let h = k.extract(LINK + 3 * Y, 4);
    let r = p.schema().rule("Cv.pairs");
    let What::Atom { key, .. } = r.facts[1].what else { panic!() };
    // rule scalar independent of play and witness
    let next = key.extract(LINK + Y, 4);
    let c = Tm::var(cl.w, 1);
    let zone = |x| i.scalars["E.zone"].at(&[ctx, x]).resize(4);
    let t = Terms {
        c,
        stamp: cl.rank(c),
        sp,
        ray,
        h: [h, next],
        state: from_fn(|b| i.scalars["E.jkey"].at(&[ray[0], ray[1], h, Tm::nat(1, b)])),
        zone: zone(ray[0]),
        anchor_zone: zone(y),
        pot,
        cl,
    };
    p.add(
        NAME,
        Claim {
            pred: PRED.into(),
            ix_w: cl.w,
            priority: 500,
            rank: t.stamp,
            valid: cl.valid(c),
            guard: y.app(sp).eqb(cl.y(c).app(cl.sp(c))),
            effect: t.violate().not().or(t.outlet(0)).or(t.outlet(1)),
        },
        move |s| {
            let a = s.project(s.root(), "Cv.pairs");
            s.cite(a[2], AWL, t.stamp.app(sp));
            for &v in &a[..2] {
                s.project(v, "E.pair_facts");
                for j in 0..2 {
                    s.call(v, "E.pair_port", Tm::nat(1, j));
                }
            }
            for &v in &a[..2] {
                s.invoke_at(v, "E.RootBan");
            }
        },
    );
    let support = Support { patterns, labels: profiles::hints(ir, cl.profile) };
    p.certify_with_dynamic(NAME, move |b| certificate(b, t, &support));
    move |c, s| pot.phi(c, s)
}

/// Data extracted from the claim challenge.
struct Game {
    t: Terms,
    compat: Tm,
    diagonal: [Tm; 2],
    /// Per ray: static palette pair constraints
    book: [[Tm; 2]; 2],
    root: [Vec<I>; 2],
    awl: crate::joins::Rule,
    edge: Tm,
    deadline: Tm,
}

fn instance(b: &crate::band_claims::Builder, t: Terms) -> Game {
    let q = b.query();
    let awl = q.rules[0];
    let crate::relational_algebra::Node::And(_, x) = awl.effect.node() else { panic!() };
    let crate::relational_algebra::Node::Ult(_, deadline) = x.node() else { panic!() };
    let crate::relational_algebra::Node::Row(_, edge) = deadline.node() else { panic!() };

    let effect = |call: I, y: I| {
        let c = &b.calls()[call];
        let rule = b.schema().rule(&c.rule);
        let What::Scalar(v) = rule.facts[y].what else { panic!() };
        let args = [c.atom.key(), c.play, c.witness];
        let mut subst = crate::band_claims::sub(&args);
        subst(v)
    };
    let root = from_fn(|j| {
        q.cfg.dynamic.keys().copied().filter(|&i|
        matches!(&b.origins()[i],crate::band_claims::Origin::Claim(a,_,_) if *a==b.calls()[0].atoms[j])
    ).collect()
    });
    Game {
        t,
        compat: effect(1, 4),
        diagonal: from_fn(|i| effect(1 + 3 * i, 3)),
        book: from_fn(|i| from_fn(|j| effect(2 + 3 * i + j, 0))),
        root,
        awl,
        edge,
        deadline,
    }
}

/// Assume an arc violating the clause and not paying out. On adjacent
/// rays use the whitelist at the clause rank. First generate a relation
/// of possible layers (clause plus relative gap and cell data) using
/// angular compatibility with the anchor. For a diagonal layer one ray
/// equals the anchor; lookup possible adjacent pairs. See `off` for
/// the other layers. In these scripts, reaching an empty relation ends
/// a branch successfully (early exit via ?).
fn certificate(
    b: &crate::band_claims::Builder,
    t: Terms,
    s: &Support,
) -> (crate::relational_algebra::Thm, crate::joins::Choices) {
    let q = b.query();
    let g = instance(b, t);
    factor::prove_dynamic(q, |e| {
        e.focus(&q.pos[..2]);
        e.touch(&[
            t.zero(0),
            t.zero(1),
            g.diagonal[0],
            g.diagonal[1],
            g.compat,
            g.book[0][0],
            g.book[0][1],
            g.book[1][0],
            g.book[1][1],
        ])?;
        let clauses = e.scan(t.c)?;
        e.learn(&clauses, g.awl.guard)?;
        e.record(g.awl.effect)?;
        let edges = e.scan(g.edge)?;

        // Trim to whitelist rows possibly relevant at some demand rank.
        let (lower, min) = e.min_rank(&clauses, t.stamp, &[t.sp])?;
        e.proof().le_lt_trans(lower, t.stamp, g.deadline);
        let edges = e.join_range(&min, &edges, &[t.sp], lower, g.deadline)?;
        let edges = e.select(&edges, &[g.edge])?;

        let layers = e.scan(Tm::pack(&[t.anchor_zone, t.zone, t.h[0]]))?;
        let mut layers = e.filter(&layers, &[g.compat])?;
        let tests: Vec<_> = (0..2).map(|i| t.base(i).or(Potential::active(t.code(i)))).collect();
        for i in 0..2 {
            layers = e.partition(&layers, t.zero(i), |e, diag_layers| {
                e.record(g.diagonal[i])?;
                let r = e.join(&clauses, &diag_layers, &[t.anchor_zone])?;
                // Pre-filter on necessary potential activations (see
                // below); first diagonal is seam so either side suffices.
                let wanted = if i == 0 { tests[0].or(tests[1]) } else { tests[0].and(tests[1]) };
                if i != 0 {
                    for &test in &tests {
                        also(e.proof(), test);
                    }
                }
                also(e.proof(), wanted);
                let r = e.filter(&r, &[wanted])?;
                let a = e.join_range(&r, &edges, &[t.bucket(), t.ray[i]], t.stamp, g.deadline)?;
                let a = e.filter(&a, &[t.violate()])?;
                refute(&g, e, a, &[0, 1])
            })?;
        }
        // A violation off-diagonal requires a true source and false
        // target bit. Thus in each layer either the base bit is right
        // or deviations are enabled there.
        for w in &tests {
            also(e.proof(), *w);
        }

        let kind = [t.anchor_zone, t.pot.cut.row(t.c)];
        let cuts = e.distinct(&clauses, &kind)?;
        let r = e.join(&cuts, &layers, &[t.anchor_zone])?;
        let r = e.filter(&r, &tests)?;
        let r = e.join(&r, &clauses, &kind)?;
        off(&g, e, s, &r, &edges)
    })
}

/// Refute rows: static incompatibility, outlet test, or root loss.
fn refute(g: &Game, e: &mut Engine, r: Rel, sides: &[I]) -> Step {
    let mut tests = vec![];
    let mut dyns = vec![];
    for &i in sides {
        tests.extend(g.book[i]);
        tests.extend(g.t.cl.profile.tests(g.t.c, g.t.ray[i], g.t.h[i]).map(Tm::not));
        dyns.extend_from_slice(&g.root[i]);
    }
    let r = e.filter(&r, &tests)?;
    let r = e.filter_dynamic(&r, &dyns)?;
    panic!("surviving arc blocks: {}", r.n());
}

// Learn by contradiction. Some Boolean reasoning is eager in RA; we
// don't mind skipped cases.
fn also(p: &mut crate::relational_algebra::Proof, t: Tm) {
    p.disprove(t.not(), |_| Ok::<_, ()>(())).unwrap();
    assert!(p.knows(t));
}

const J: I = 6;
const M: I = 1 << J;

#[derive(Default)]
struct FrameData {
    bucket: I,
    low: I,
    base: [I; 2],
    flip: [BTreeMap<I, I>; 2],
    mark: BTreeMap<profiles::Mark, I>,
}

impl Terms {
    fn sig(self, i: I) -> Tm {
        self.state[i].resize(SIG)
    }

    fn pipe(self, i: I, j: I) -> Tm {
        self.cl.profile.port(self.ray[i], j)
    }

    fn keys(self) -> [Tm; 8] {
        [
            self.sig(0),
            self.sig(1),
            self.ray[0],
            self.ray[1],
            self.pipe(0, 0),
            self.pipe(0, 1),
            self.pipe(1, 0),
            self.pipe(1, 1),
        ]
    }
}

/// Dense slab masks. For each block (in one bucket), allow-mask
/// for each signature value in that bucket, and stop-mask for each
/// ray there, separately for i=0,1. Keys need only cover the ones
/// seen among the whitelist edges (or used in `allow`).
fn slab(
    e: &mut Engine,
    t: Terms,
    blocks: &[FrameData],
    edges: &Rel,
    b: Tm,
) -> factor::Step<([Tm; 8], [Tm; 8])> {
    let bk = t.bucket();
    let keys = t.keys();
    let mut buckets = BTreeMap::<I, [BTreeSet<I>; 8]>::new();
    let mut cols = vec![bk];
    cols.extend(keys);
    let data = e.select(edges, &cols)?.data();
    for j in 0..edges.n() {
        let a = buckets.entry(data[0].get(j).to_usize()).or_default();
        for i in 0..8 {
            a[i].insert(data[i + 1].get(j).to_usize());
        }
    }

    // Also cover exceptions in the potential (possibly absent
    // among surviving edges, but used in proof of `allow`).
    for f in blocks {
        let a = buckets.entry(f.bucket).or_default();
        for i in 0..2 {
            a[i].extend(f.flip[i].keys().copied());
        }
    }
    let cap = buckets.values().map(|a| a.iter().map(BTreeSet::len).sum::<I>()).max().unwrap();

    let mut offsets = Vec::new();
    let mut masks = Column::new(M);
    for f in blocks {
        offsets.push(masks.len());

        for (i, ks) in buckets[&f.bucket].iter().enumerate() {
            for k in ks {
                let mask = f.mask(i, *k);
                masks.push(&Bv::new(M, mask));
            }
        }
    }
    let w = crate::relational_algebra::bits(masks.len());
    let masks = Table::lit(masks);
    let off = Table::lit(Column::from_fn(w, offsets.len(), |i| Bv::new(w, offsets[i]))).row(b);
    let loc = from_fn(|i| {
        let k = bk.app(keys[i]);
        let ow = crate::relational_algebra::bits(cap);
        let mut ks = Column::new(k.w());
        let mut index = Column::new(ow);
        for (&bucket, kss) in &buckets {
            let mut num = kss[..i].iter().map(BTreeSet::len).sum();
            for &v in &kss[i] {
                ks.push(&Bv::new(k.w(), (bucket << keys[i].w()) | v));
                index.push(&Bv::new(ow, num));
                num += 1;
            }
        }
        Table::lit(index).row(Table::lit(ks).rank(k))
    });
    Ok((loc, loc.map(|x| masks.row(off.add(x.resize(w))))))
}

#[derive(Clone, Copy)]
struct Block {
    // Descriptor row address.
    addr: Tm,
    b: Tm,
    j: Tm,
    low: Tm,
    base: [Tm; 2],
    allow: [Tm; 2],
    stop: [Tm; 2],
    port: [[Tm; 2]; 2],
    loc: [Tm; 4], // within-block mask-table indices; depend just on edge
}

/// Pack profiles of descriptors in blocks of M, homogeneous
/// in spine and zone, sorted by minimum rank. Pad final blocks. Block metadata
/// includes two base masks; desired signature masks and blocker masks
/// live in a slab. Record the address of our hypothetical
/// solution and certify the metadata for that descriptor.
fn pack(g: &Game, e: &mut Engine, s: &Support, r: &Rel, edges: &Rel) -> factor::Step<(Block, Rel)> {
    let t = g.t;
    let fields = e
        .select(
            r,
            &[t.bucket(), t.stamp, t.c, t.h[0], t.h[1], t.code(0), t.code(1), t.base(0), t.base(1)],
        )?
        .data();
    let get = |j: I, k: I| fields[j].get(k).to_usize();
    let mut order: Vec<_> = (0..r.n()).collect();
    order.sort_by_cached_key(|&k| (get(0, k), get(1, k)));

    let mut blocks: Vec<FrameData> = vec![];

    let mut codes: [Vec<I>; 2] = Default::default();

    // One bucket at a time. Group descriptors into profiles by
    // their allow patterns and stop sets (restrict labels to the
    // applicable gap and zone). Record per profile:
    // - mask slot (also recorded per descriptor as 'positions')
    // - intersection of projection hints for each stop.
    // A stop with no unanimously good projection gets charged
    // individually. Else choose one projection and also allow
    // stopping on its whole fiber.
    let mut positions = vec![0; r.n()];
    for group in order.chunk_by(|&a, &b| get(0, a) == get(0, b)) {
        let bucket = get(0, group[0]);
        let sp = bucket % (1 << SP);
        let mut profiles = BTreeMap::new();
        let mut idx = M;
        for &k in group {
            let c = get(2, k);
            let allow =
                profiles::Allow { base: [get(7, k), get(8, k)], code: [get(5, k), get(6, k)] };
            let mut avail = vec![];
            let mut stops = vec![];
            let gap = [get(3, k), get(4, k)];
            for &(x, d, f) in &s.labels[c] {
                for i in 0..2 {
                    if d as I == gap[i] && rays()[x as I].d == ((bucket >> SP) + 2 * i) % 12 {
                        stops.push((i, x as I));
                        avail.push(f);
                    }
                }
            }
            let (a, fs) = profiles.entry((allow, stops)).or_insert_with(|| {
                if idx == M {
                    blocks.push(FrameData { bucket, low: get(1, k), ..FrameData::default() });
                    for c in &mut codes {
                        c.resize(blocks.len() * M, 0);
                    }
                    idx = 0;
                }
                let a = (blocks.len() - 1) * M + idx;
                idx += 1;
                (a, vec![3u8; avail.len()])
            });
            for (p, v) in fs.iter_mut().zip(avail) {
                *p &= v;
            }
            positions[k] = *a;
        }
        for ((allow, stops), (a, fs)) in profiles {
            let idx = a % M;
            let block = &mut blocks[a / M];
            for i in 0..2 {
                block.base[i] |= allow.base[i] << idx;
                codes[i][a] = allow.code[i];
                for &x in &s.patterns[allow.code[i]] {
                    *block.flip[i].entry(x).or_default() |= 1 << idx;
                }
            }

            for ((i, x), f) in stops.into_iter().zip(fs) {
                use profiles::{Stop::*, pipe};
                let m = if f == 0 {
                    Ray(x)
                } else {
                    let j = f.trailing_zeros() as I;
                    Pipe(j, pipe(sp, x, j))
                };
                *block.mark.entry((i, m)).or_default() |= 1 << idx;
            }
        }
    }

    let n = blocks.len();
    let w = crate::relational_algebra::bits(n);
    let pos = Table::lit(Column::from_fn(w + J, r.n(), |k| Bv::new(w + J, positions[k])));
    let unary = pos.row(Tm::index(r.n()));
    let addr = pos.row(r.frame().i());
    e.hide(addr);
    let mut cols = r.frame().cols().to_vec();
    cols.push(unary);
    let mut terms = r.terms().to_vec();
    terms.push(addr);
    let r = e.rel(r.frame().with(cols), terms)?;

    let b = addr.extract(J, w);
    let j = addr.resize(J);
    let bucket =
        Table::lit(Column::from_fn(4 + SP, n, |k| Bv::new(4 + SP, blocks[k].bucket))).row(b);
    let low = Table::lit(Column::from_fn(RANK_W, n, |k| Bv::new(RANK_W, blocks[k].low))).row(b);
    let base =
        from_fn(|i| Table::lit(Column::from_fn(M, n, |k| Bv::new(M, blocks[k].base[i]))).row(b));
    let codes = codes.map(|c| table(t.code(0).w(), &c).row(addr));
    e.learn(
        &r,
        Tm::all(&[
            addr.below(n * M),
            codes[0].eqb(t.code(0)),
            codes[1].eqb(t.code(1)),
            b.below(n),
            bucket.eqb(t.bucket()),
            t.stamp.ult(low).not(),
            bit(base[0], j).eqb(t.base(0)),
            bit(base[1], j).eqb(t.base(1)),
        ]),
    )?;

    let (loc, [a0, a1, x0, x1, p00, p01, p10, p11]) = slab(e, t, &blocks, edges, b)?;
    let loc = loc[..4].try_into().unwrap();
    Ok((
        Block {
            addr,
            port: [[p00, p01], [p10, p11]],
            loc,
            b,
            j,
            low,
            base,
            allow: [a0, a1],
            stop: [x0, x1],
        },
        r,
    ))
}

/// Check the masks on one side. The key sets used for proving
/// these sparse-bit conditions are typically much smaller than the
/// edge set itself.
fn certify(g: &Game, e: &mut Engine, r: &Rel, blocks: &Rel, edges: &Rel, b: Block, i: I) -> Step {
    let t = g.t;
    let bucket = t.bucket();

    // First two possible reasons to stop: raw pipe projection is
    // already blocked (by static incompatibility or by outlet).
    let tests = t.cl.profile.tests(t.c, t.ray[i], t.h[i]);
    for j in 0..2 {
        let mask = b.port[i][j];
        e.branch(bit(mask, b.j), |e| {
            let keys = e.distinct(edges, &[bucket, t.pipe(i, j)])?;
            let slab = e.join(blocks, &keys, &[bucket])?;
            let a = e.expand_mask(&slab, mask, b.j)?;
            let a = e.join(&a, r, &[b.b, b.j])?;
            e.filter(&a, &[g.book[i][j], tests[j].not()])?;
            Ok(())
        })?;
    }

    // Remaining stop bits use individual ray checks.
    e.branch(bit(b.stop[i], b.j), |e| {
        let [h, k] = b.port[i];
        let projected = h.or(k);
        let mask = b.stop[i].and(projected.not());
        e.proof().mask_or(h, k, b.j);
        e.proof().mask_not(projected, b.j);
        e.proof().mask_and(b.stop[i], projected.not(), b.j);

        let keys = e.distinct(edges, &[bucket, t.ray[i]])?;
        let slab = e.join(blocks, &keys, &[bucket])?;
        let a = e.expand_mask(&slab, mask, b.j)?;
        let a = e.join(&a, r, &[b.b, b.j])?;
        refute(g, e, a, &[i])
    })?;

    // Establish permission, split by the default decision.
    e.branch(bit(b.allow[i], b.j).not(), |e| {
        let flip = t.flip(i);
        let base = bit(b.base[i], b.j);
        e.branch(base, |e| {
            // Would allow by default: check removed bits have a flip.
            also(e.proof(), flip.not());
            let mask = b.base[i].and(b.allow[i].not());
            e.proof().mask_not(b.allow[i], b.j);
            e.proof().mask_and(b.base[i], b.allow[i].not(), b.j);
            let keys = e.distinct(edges, &[bucket, t.sig(i)])?;
            let slab = e.join(blocks, &keys, &[bucket])?;
            let a = e.expand_mask(&slab, mask, b.j)?;
            let p = e.locate(&a, &[t.code(i), t.sig(i)])?;
            e.assert_pos(&a, t.pot.exception(p[0], p[1]));
            Ok(())
        })?;

        // Wouldn't allow by default: there must be a flip. On
        // profiles of this kind joined with flip records, check
        // that the permit mask includes the descriptor.
        also(e.proof(), flip);
        e.record(flip)?;
        let slots = e.scan(b.addr)?;
        // Filter slots explicitly (base already known false).
        let p = e.locate(&slots, &[b.base[i], b.j])?;
        let slots = e.retain(&slots, &[bit(p[0], p[1]).not()])?;
        let a = e.scan(t.pot.flips.rank(t.code(i).app(t.sig(i))))?;
        let a = e.join(&slots, &a, &[t.code(i)])?;
        let p = e.locate(&a, &[b.allow[i], b.j])?;
        e.assert_pos(&a, bit(p[0], p[1]));
        Ok(())
    })
}

/// Verify off-diagonal using the masks.
fn off(g: &Game, e: &mut Engine, s: &Support, r: &Rel, edges: &Rel) -> Step {
    let (b, r) = pack(g, e, s, r, edges)?;
    let blocks = e.scan(b.b)?;
    for i in 0..2 {
        certify(g, e, &r, &blocks, edges, b, i)?;
    }

    // Both permit this descriptor and no blocker mask stops it.
    let p = e.proof();
    p.mask_and(b.allow[0], b.allow[1], b.j);
    p.mask_or(b.stop[0], b.stop[1], b.j);
    let ok = b.allow[0].and(b.allow[1]);
    let stop = b.stop[0].or(b.stop[1]);
    p.mask_not(stop, b.j);
    p.mask_and(ok, stop.not(), b.j);
    let remain = ok.and(stop.not());
    assert!(p.knows(bit(remain, b.j)));

    // Join only one row per (block,adjacent edge), not descriptor.
    // Require lifetime at least through block start.
    p.le_lt_trans(b.low, g.t.stamp, g.deadline);

    let mut cols = vec![g.t.bucket(), g.deadline];
    cols.extend(b.loc);
    let edges = e.select(edges, &cols)?;
    let check = e.join_range(&blocks, &edges, &[g.t.bucket()], b.low, g.deadline)?;

    // Typically empty. For residual bits (in blocks with varying
    // ranks), check it was just that the edge already expired.
    let a = e.expand_mask(&check, remain, b.j)?;
    let a = e.join(&a, &r, &[b.b, b.j])?;
    let p = e.locate(&a, &[g.t.stamp, g.deadline])?;
    e.assert_pos(&a, p[0].ult(p[1]).not());
    Ok(())
}

impl FrameData {
    /// Mask slots:
    /// 0–1 signature allow (one per side)
    /// 2–3 combined ray stop
    /// 4–7 pipe stop (one per (side, endpoint))
    fn mask(&self, slot: I, k: I) -> I {
        use profiles::{Stop::*, pipe};
        let stop = |i, m| self.mark.get(&(i, m)).copied().unwrap_or(0);
        if slot < 2 {
            self.base[slot] ^ self.flip[slot].get(&k).copied().unwrap_or(0)
        } else if slot < 4 {
            let i = slot - 2;
            let port = |j| stop(i, Pipe(j, pipe(self.bucket % (1 << SP), k, j)));
            stop(i, Ray(k)) | port(0) | port(1)
        } else {
            stop((slot - 4) / 2, Pipe(slot % 2, k))
        }
    }
}
