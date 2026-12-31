//! Positive labelling and survival at gates.
//!
//! For shot seen at a site of our derivation, we will know the label
//! of each coordinate is valid and the labels pass the unary and
//! adjacency gates (their expiry is strictly after the site).
//!
//! To prove this use rectangles of the raw cover. Each rectangle
//! identifies a square and diagonal, zone, and pipes at the endpoints
//! of that diagonal. At the other diagonal we have a choice from
//! each of two sets; these choices are entries with expiry stamps.
//!
//! At each rectangle, check facts about the zone and endpoints. At
//! each join pair (rectangle, entry), check facts involving that
//! middle corner, in particular all the adjacency facts between
//! it and both endpoints. We'll check these up to the last possible
//! support time (have to have a surviving entry on both sides).
//!
//! The orientation bit varies by row. Check with corner indices
//! computed. In transferring to the effect of the claim, case split
//! on the orientation.

use super::*;

pub const CLAIM: Name = "T.Label";

/// The same proofs of gate and validity facts apply to both the claim and its concrete witness.
#[derive(Default)]
struct Facts {
    ok: Vec<Tm>,
    deadlines: Vec<Tm>,
}

impl Facts {
    /// Statement at t
    fn at(&self, t: Tm) -> Tm {
        let mut facts = self.ok.clone();
        facts.extend(self.deadlines.iter().map(|&d| t.ult(d)));
        Tm::all(&facts)
    }

    /// Check slightly stronger for efficiency. Enough on [lo,hi).
    fn holds(&self, lo: Tm, hi: Tm) -> Tm {
        let mut facts = self.ok.clone();
        facts.extend(self.deadlines.iter().map(|&d| le(hi, d)));
        imp(lo.ult(hi), Tm::all(&facts))
    }

    fn learn(&self, p: &mut Proof, lo: Tm, hi: Tm, t: Tm) {
        p.le_lt_trans(lo, t, hi);
        assert!(p.knows(self.holds(lo, hi)));
        for &d in &self.deadlines {
            p.lt_le_trans(t, hi, d);
        }
        assert!(p.knows(self.at(t)));
    }
}

#[derive(Clone, Copy)]
struct Corner {
    u: Tm,   // atlas index
    a: Tm,   // alpha
    q: Tm,   // actual
    val: Tm, // coded
}

#[derive(Clone, Copy)]
struct Context {
    l: Labels,
    g: Gates,
    b: Tm,
    z: Tm,
    coded: Tm,
}

impl Context {
    fn corner(self, u: Tm, q: Tm) -> Corner {
        let a = self.l.alpha(self.b, self.coded, u);
        Corner { u, a, q, val: self.l.qa.cipher(a, q).safe() }
    }
    fn zone(self, f: &mut Facts) {
        f.ok.push(self.l.za.valid(self.b, self.z));
        f.deadlines.push(self.g.expiry(self.g.zp.row(self.b), self.coded));
    }
    fn one(self, f: &mut Facts, c: Corner) {
        f.ok.push(self.l.qa.valid(c.a, c.q));
        let family = self.g.one(self.b, self.coded, c.u);
        f.deadlines.push(self.g.expiry(family, c.val));
    }
    fn two(self, f: &mut Facts, c: Corner, axis: I, neighbor: Corner) {
        let family = self.g.two(self.b, self.coded, c.u, Tm::nat(1, axis), neighbor.val);
        f.deadlines.push(self.g.expiry(family, c.val));
    }
}

#[derive(Clone, Copy)]
pub struct Positive {
    pub l: Labels,
    pub g: Gates,
    pub keys: Keys,
    pub tracked: Table,
}

impl Positive {
    fn context(self, sq: Tm, z: Tm) -> Context {
        let b = self.l.book.row(sq);
        Context { l: self.l, g: self.g, b, z, coded: self.l.za.cipher(b, z).safe() }
    }

    fn effect(self, sq: Tm, y: Tm, open: Tm) -> Tm {
        let mut f = Facts::default();
        let x = self.context(sq, shot_z(y));
        x.zone(&mut f);
        let c: [Corner; 4] = from_fn(|u| x.corner(idx(u), shot_q(y, u)));
        for u in 0..4 {
            x.one(&mut f, c[u]);
            for j in 0..2 {
                x.two(&mut f, c[u], j, c[u ^ (j + 1)]);
            }
        }
        f.at(open)
    }

    pub fn valid(self, ix: Tm) -> Tm {
        self.keys.valid(ix).and(self.tracked.row(ix))
    }
    pub fn rank(self, ix: Tm) -> Tm {
        self.keys.pre.row(ix).sub(Tm::nat(RANK_W, 81))
    }

    fn claim(self) -> Claim {
        let ix = Tm::var(JOB, 1);
        let k = Tm::var(SCENE + SHOT, 0);
        let sq = k.resize(SQ);
        Claim {
            pred: "T.Sym".into(),
            ix_w: JOB,
            valid: self.valid(ix),
            rank: self.rank(ix),
            priority: 0,
            guard: sq.eqb(self.keys.sq.row(ix)),
            effect: self.effect(sq, k.extract(SCENE, SHOT), self.keys.open.row(ix)),
        }
    }
}

#[derive(Clone, Copy)]
struct Verifier {
    pos: Positive,
    cov: raw::Cover,
    start: Table, // first tracked stamp per square
    end: Table,   // supremal expiry for set
}

/// Symbolic data at a rectangle.
#[derive(Clone, Copy)]
struct Rect {
    ctx: Context,
    diag: Tm,
    end: [Corner; 2],
    lo: Tm,
    hi: Tm,
}

impl Rect {
    fn facts(self) -> Facts {
        let mut f = Facts::default();
        self.ctx.zone(&mut f);
        for c in self.end {
            self.ctx.one(&mut f, c);
        }
        f
    }

    /// Middle corner j is diagonal ^ 1 ^ 3*j.
    /// Adjacent via axis 0 to endpoint j, axis 1 to opposite.
    fn joint(self, j: I, q: Tm) -> Facts {
        let mut f = Facts::default();
        let mid = self.ctx.corner(self.diag.resize(2).xor(idx(1 ^ (3 * j))), q);
        self.ctx.one(&mut f, mid);
        for axis in 0..2 {
            let end = self.end[j ^ axis];
            self.ctx.two(&mut f, end, axis, mid);
            self.ctx.two(&mut f, mid, axis, end);
        }
        f
    }
}

impl Verifier {
    fn max(self, r: Tm, j: I) -> Tm {
        self.end.row(self.cov.rect.set[j].row(r))
    }

    fn rect(self, r: Tm) -> Rect {
        let t = self.cov.rect;
        let diag = t.diag.row(r);
        let sq = t.sq.row(r);
        let ctx = self.pos.context(sq, t.zone.row(r));
        Rect {
            ctx,
            diag,
            end: from_fn(|k| ctx.corner(diag.resize(2).xor(idx(3 * k)), t.q[k].row(r))),
            lo: self.start.row(sq),
            hi: min(self.max(r, 0), self.max(r, 1)),
        }
    }

    fn learn(self, p: &mut Proof, point: raw::Point, t: Tm) {
        let r = point.rect;
        let e = self.cov.entry;
        let n = self.cov.rect.sq.n();
        let m = e.q.n();
        let rect = self.rect(r);

        let k = Tm::index(m);
        let bound = le(e.until.row(k), self.end.row(e.set.row(k)));
        for j in 0..2 {
            let i = point.ix[j];
            p.check(m, i, bound);
            p.lt_le_trans(t, e.until.row(i), self.max(r, j));
        }
        p.lt_min(t, self.max(r, 0), self.max(r, 1));

        // Rectangle facts
        let x = Tm::index(n);
        let u = self.rect(x);
        p.check(n, r, u.facts().holds(u.lo, u.hi));
        rect.facts().learn(p, rect.lo, rect.hi, t);

        // East and west joints
        for j in 0..2 {
            let i = point.ix[j];
            let hi = min(rect.hi, e.until.row(i));
            p.lt_min(t, rect.hi, e.until.row(i));

            let join = rows(n, r)
                .eqjoin(&rows(m, i), p, self.cov.rect.set[j].row(x), e.set.row(k), I::MAX)
                .unwrap();
            let y = Tm::var(bits(m), 1);
            let facts = u.joint(j, e.q.row(y));
            p.check_on(&join, facts.holds(u.lo, min(u.hi, e.until.row(y))));

            rect.joint(j, e.q.row(i)).learn(p, rect.lo, hi, t);
        }
    }

    fn prove(self, b: &Builder) -> Thm {
        let hyps = b.query().hyps();
        let mut p = Proof::new(&hyps);
        let ix = b.ix();
        let keys = self.pos.keys;
        let n = keys.n();

        // Activate raw and learn start bound.
        let raw = b.problem().claim(raw::RAW);
        let i = Tm::index(n).resize(JOB);
        let ok = imp(
            self.pos.valid(i),
            Tm::all(&[
                raw.valid.subst(|_| i),
                raw.rank.subst(|_| i).ult(self.pos.rank(i)),
                le(self.start.row(keys.sq.row(i)), keys.open.row(i)),
            ]),
        );
        let j = p.bound(ix, n);
        p.check(n, j, ok);
        // p.check's row terms involve resized ix; align
        assert!(p.knows(raw.valid));
        assert!(p.knows(b.query().rules[0].guard));

        let sq = b.key().resize(SQ);
        let y = b.key().extract(SCENE, SHOT);
        let point = self.cov.decode(sq, y);
        self.learn(&mut p, point, keys.open.row(ix));

        crate::joins::saturate(&mut p, &hyps);
        p.both(self.cov.rect.diag.row(point.rect), |_, _| {});
        p.prove(Tm::bool(false))
    }
}

pub(super) fn add(
    d: &Draft,
    sites: &[Site],
    keys: Keys,
    l: Labels,
    cov: raw::Cover,
    p: &mut Register,
) -> (Positive, Versions) {
    let mut track = vec![0; sites.len()];
    let mut start = vec![(1 << RANK_W) - 1; 1 << SQ];
    for stage in d.batches.iter().flat_map(|b| &b.book.stages) {
        let s = sites[stage.site];
        track[s.id] = 1;
        let lo = &mut start[s.job.data.sq];
        *lo = (*lo).min(s.phase.snap.open);
    }

    let mut end = vec![0; 1 << cov.entry.set.w()];
    for (s, v) in cov.entry.set.data().iter().zip(cov.entry.until.data().iter()) {
        let hi = &mut end[s.to_usize()];
        *hi = (*hi).max(v.to_usize());
    }

    let (g, versions) = d.gates(sites);
    let pos = Positive { keys, l, g, tracked: list(1, &track) };
    let v = Verifier { pos, cov, start: list(RANK_W, &start), end: list(RANK_W, &end) };
    p.add(CLAIM, pos.claim(), |s| {
        let (a, i) = (s.root(), s.ix());
        s.cite(a, raw::RAW, i);
    });
    p.certify_with(CLAIM, move |b| v.prove(b));
    (pos, versions)
}

impl Positive {
    /// From Trial, cite positive facts for the target shot.
    pub fn cite(self, s: &mut Session, site: Tm) {
        let a = s.root();
        let b = s.project(a, "T.trial_pair")[0];
        let y = s.project(b, "T.pair_facts")[1];
        s.cite(y, CLAIM, site);
    }

    pub fn earlier(self, site: Tm, d: Data) -> Tm {
        Tm::all(&[
            self.valid(site),
            d.square().eqb(self.keys.sq.row(site)),
            self.rank(site).ult(d.rank),
        ])
    }
}
