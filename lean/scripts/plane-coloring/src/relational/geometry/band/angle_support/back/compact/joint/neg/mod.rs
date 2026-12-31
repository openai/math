//! Proofs of the negative leg waivers in the joint arc cover.
//!
//! Consider one of the ray waivers for a candidate (task and arc
//! shape, assigned packet). After removing simple allowances,
//! we need to show each residual bit corresponds to a ray ruled
//! out, e.g. by citing an earlier pair exclusion.
//!
//! Rather than expand all these bits, subtract in bulk using
//! especially prolific blockers:
//! * ray itself absent due to the input symbol mask;
//! * statically impossible pair on port 0;
//! * likewise port 1.
//!
//! Candidates can share a template: addressing data to obtain the
//! residual bitmap, plus data determining the three bulk blockers,
//! optionally dropping some. (`usage` proposes which to drop.)
//! We work at word granularity on these templates (`stripped`).
//! For each blocker type, on each key (blocker data and coordinate
//! block), give a mask for removing bits from all words on this key,
//! and prove it bitwise by the corresponding blocker test
//! (`subtract`). Re-expand to the candidates only after all three
//! passes. Handle remaining bits individually via dynamic citations.
//!
//! This after a special case for zero leg gap (`seam`): there's at
//! most one ray to check there.
//!
//! As elsewhere: candidate proof data only, not trusted.

use super::*;
use crate::band_claims::{Atom, Builder, Origin, Session};
use crate::joins::factor::{Engine, Rel, Step};

mod oracle;
pub(super) use oracle::Oracle;
mod subtract;
mod usage;

/// Negative reasons on a leg or on the adjacent pair.
pub(super) fn setup(ctx: &Context, s: &mut Session, pairs: &[Atom], code: &Code) {
    // Choose one symbol-mask token for each task.
    let token = ctx.mask().token(code.sym(s.ix()).resize(EDGE), s.rank());
    let w = s.ix().w();
    let ix = Column::from_fn(w, code.n, |j| Bv::new(w, j));
    let tokens = crate::relational_algebra::Program::new(&[s.ix()], &[token])
        .eval(code.n, &[&ix])
        .pop()
        .unwrap();
    let chosen = Table::intern(tokens).row(s.ix());

    ctx.cite(s, pairs[2], Pred::Pair);
    for &a in &pairs[..2] {
        let end = s.project(a, "E.pair_facts")[1];
        s.cite(end, mask::NAME, chosen);
        if let Some(g) = ctx.groups.get(&Pred::Sym) {
            g.cite(s, end);
        }
        ctx.cite(s, a, Pred::Pair);
    }
}

fn bit(word: Tm, lo: Tm) -> Tm {
    word.lshr(lo).resize(1)
}

fn isolate(e: &mut Engine, b: &Builder) {
    e.forget_branch();
    e.focus(&[b.claim().guard]);
}

fn citation(b: &Builder, leg: Atom) -> (usize, Tm) {
    let end = b
        .calls()
        .iter()
        .filter(|c| c.rule == "E.pair_facts" && c.atom == leg)
        .map(|c| c.atoms[1])
        .collect::<Vec<_>>();
    b.origins()
        .iter()
        .enumerate()
        .find_map(|(i, o)| match o {
            Origin::Claim(a, n, t) if n == mask::NAME && end.contains(a) => Some((i, *t)),
            _ => None,
        })
        .unwrap()
}

fn raw(b: &Builder, leg: Atom, side: Tm) -> Tm {
    let call = b
        .calls()
        .iter()
        .find(|c| c.rule == "E.pair_port" && c.atom == leg && c.play == side)
        .unwrap();
    let rule = b.schema().rule(&call.rule);
    let crate::band_claims::What::Scalar(t) = rule.facts[0].what else { panic!("pair port fact") };
    let args = [leg.key(), call.play, call.witness];
    crate::band_claims::sub(&args)(t)
}

// Candidate columns. Page determines coordinate domain (slot and
// spine); the three pointers determine residual waived words. After
// that: task and leg gap for dynamic checks, slot for Mask.
const PAGE: usize = 0;
const TASK: usize = 4;
const GAP_COL: usize = 5;

/// Label coordinates at cursor. Functions:
/// * page → last word index
/// * page, label → ray
/// * page, ray → label
/// * three pointers and word index → residual waiver word
pub(super) struct Layout<'a> {
    pub label: Tm,
    pub last: &'a dyn Fn(Tm) -> Tm,
    pub decode: &'a dyn Fn(Tm, Tm) -> Tm,
    pub encode: &'a dyn Fn(Tm, Tm) -> Tm,
    pub word: &'a dyn Fn(Tm, Tm, Tm, Tm) -> Tm,
}

fn block(label: Tm) -> Tm {
    label.extract(6, label.w() - 6)
}
fn low(label: Tm) -> Tm {
    label.resize(6)
}

impl Layout<'_> {
    fn waiver(&self, row: &[Tm], block: Tm) -> Tm {
        (self.word)(row[1], row[2], row[3], block)
    }

    fn at(&self, row: &[Tm], label: Tm) -> Tm {
        let p = row[PAGE];
        let b = block(label);
        bit(self.waiver(row, b), low(label)).and((self.last)(p).ult(b).not())
    }
}

const S: usize = 3;

/// If a candidate requested use of this blocker (active), give
/// the key. Test is known under the full key, even when not active.
#[derive(Clone, Copy)]
struct Blocker {
    key: Tm,
    good: Tm, // key, ray -> test
}

impl Blocker {
    fn at(self, key: Tm, y: Tm) -> Tm {
        crate::band_claims::sub(&[key, y])(self.good)
    }
    fn test(self, on: Tm, k: Tm, y: Tm) -> Tm {
        on.and(self.at(k, y).not()).not()
    }

    fn new(e: &mut Engine, key: Tm, y: Tm, test: Tm) -> Step<Self> {
        e.forget_branch();
        e.focus(&[]);
        let good = e.express(&[key, y], &[test])?[0].expect("blocker from key");

        assert!(e.proof().knows(crate::band_claims::sub(&[key, y])(good)));
        Ok(Self { key, good })
    }
}

fn blockers(
    ctx: &Context,
    e: &mut Engine,
    b: &Builder,
    leg: Atom,
    x: Tm,
    y: Tm,
    d: Tm,
) -> Step<[Blocker; S]> {
    // Key: mask ID. Activate mask citation once per task.
    let (idx, token) = citation(b, leg);
    let cite = b.query().rules[idx];
    e.forget_branch();
    e.focus(&[b.claim().valid, b.claim().guard]);
    let tasks = e.scan(b.ix())?;
    e.learn(&tasks, cite.guard)?;
    let m = ctx.mask();
    let id = m.id(token, m.zone(y));
    let mask = Blocker::new(e, id, y, cite.effect)?;

    // Key: first pipe, leg gap. Test is static pair fact.
    let mut port = |side: bool| {
        let side = Tm::bool(side);
        let q = ctx.instance.scalars["Raw.q"].at(&[x, side]);
        Blocker::new(e, q.app(d), y, raw(b, leg, side))
    };
    Ok([mask, port(false)?, port(true)?])
}

fn seam(e: &mut Engine, b: &Builder, h: &Layout, rows: &Rel, x: Tm, y: Tm) -> Step<Rel> {
    let d = rows.terms()[GAP_COL];
    isolate(e, b);
    let zero = |d: Tm| d.eqb(Tm::zero(GAP));
    e.branch(zero(d), |e| {
        e.all();
        e.touch(&[x, y])?;
        assert!(e.proof().equal(x, y));

        isolate(e, b);
        let cs = rows.cols();
        let p = cs[PAGE];
        let xv = e.locate(rows, &[x])?[0];
        let l = (h.encode)(p, xv);
        let ok = xv.eqb((h.decode)(p, l)).and(h.at(&cs, l));
        let r = e.retain(rows, &[zero(cs[GAP_COL]).and(ok)])?;

        // Usually all gone (the bits needed there mainly rule out
        // rays other than x). Otherwise the candidate bit at x is
        // ruled out too; plain tightening suffices.
        e.all();
        e.record(x.eqb(y))?;
        e.tighten_dynamic(&r)?;
        Ok(())
    })?;
    e.retain(rows, &[zero(rows.pos(GAP_COL)).not()])
}

// Template columns: page, 3 pointers, three pairs (on?, key or 0).
const COLS: usize = 4 + 2 * S;
fn flag(i: usize) -> usize {
    4 + 2 * i
}

fn templates(
    e: &mut Engine,
    b: &Builder,
    rows: &Rel,
    h: &Layout,
    bs: &[Blocker; S],
) -> Step<(Rel, Rel)> {
    let keys = bs.map(|a| a.key);
    let mut input = rows.terms()[..4].to_vec();
    input.extend(keys);
    isolate(e, b);
    let input = e.select(rows, &input)?;
    let active = usage::plan(&input, h, bs);

    let (active, r) = e.decorate(rows, active);
    let mut cols = rows.terms()[..4].to_vec();
    for (i, key) in keys.into_iter().enumerate() {
        let f = active.extract(i, 1);
        cols.push(f);
        cols.push(f.mux(key, Tm::zero(key.w())));
    }
    let (_, left, right) = e.index_keys(&r, &cols)?;
    let n = left.terms().len();
    let left = left.map(&[left.pos(TASK), left.pos(GAP_COL), left.pos(n - 1)]);
    Ok((left, right))
}

// Word columns: template with ID, block, mask.
const ID: usize = COLS;
const BLOCK: usize = ID + 1;
const MASK: usize = BLOCK + 1;

/// Every word of every template, subtracting all the active blockers.
/// At the cursor the selected bit must escape all these blockers.
fn stripped(e: &mut Engine, h: &Layout, templates: &Rel, bs: &[Blocker; S]) -> Step<Rel> {
    e.proof().split(h.label, 6);
    let b = block(h.label);
    e.proof().le_zero_left(b);
    let all = e.range(b, 1 << b.w())?;
    let mut r =
        e.bandjoin(templates, &all, Tm::zero(b.w()), (h.last)(templates.pos(PAGE)), all.pos(0))?;
    let mut cols = r.cols();
    cols.push(h.waiver(&cols, cols[BLOCK]));
    r = r.map(&cols);

    for (i, &ban) in bs.iter().enumerate() {
        let key = [PAGE, flag(i), flag(i) + 1, BLOCK].map(|j| r.terms()[j]);
        r = subtract::go(e, &r, low(h.label), &key, |key, low| {
            let y = (h.decode)(key[0], key[3].app(low));
            ban.test(key[1], key[2], y)
        })?;
    }
    Ok(r)
}

pub(super) fn prove(
    ctx: &Context,
    e: &mut Engine,
    b: &Builder,
    right: bool,
    h: Layout,
    rows: &Rel,
) -> Step {
    let leg = b.calls().iter().find(|c| c.rule == "Cv.pairs").unwrap().atoms[right as usize];
    let x = b.key().extract(EDGE, RAY);
    let y = b.key().extract(SYM + (right as usize) * RAY, RAY);
    let l = h.label;
    let p = rows.terms()[PAGE];
    assert!(e.proof().equal(y, (h.decode)(p, l)));
    assert!(e.proof().equal(l, (h.encode)(p, y)));
    assert!(e.proof().knows(h.at(rows.terms(), l)));

    for &t in &rows.terms()[..4] {
        e.hide(t);
    }
    let rows = seam(e, b, &h, rows, x, y)?;
    let d = rows.terms()[GAP_COL];
    let bs = blockers(ctx, e, b, leg, x, y, d)?;
    let (left, right) = templates(e, b, &rows, &h, &bs)?;
    let words = stripped(e, &h, &right, &bs)?;

    // Expand residual negatives and reattach candidate data.
    let r = e.expand_mask(&words, words.terms()[MASK], low(l))?;
    let r = r.map(&[r.pos(ID), (h.decode)(r.pos(PAGE), r.pos(BLOCK).app(r.pos(MASK + 1)))]);
    let pairs = e.eqjoin(&left, &r, left.pos(2), r.pos(0))?;
    let r = pairs.map(&[pairs.pos(0), pairs.pos(1), pairs.pos(4)]);
    let core = e.rel(r.frame().clone(), vec![b.ix(), d, y])?;

    isolate(e, b);
    let mut tests = e.tests(&core)?;
    tests.retain(|t| matches!(t, crate::joins::Test::Dynamic(..)));
    e.retain_dynamic(&core, &tests)?;
    Ok(())
}
