//! Hints and auxiliary claims for joining edge rays.
//!
//! Example: a challenge gave an E.Sym matching a note. We can work
//! backwards from a q in that vertex's frame to the raw q in the
//! spine frame. Thus when scanning ray IDs we can join on this q as
//! well as (say) the spine-index equality, and avoid a potentially
//! large intermediate table.
//!
//! We use three static claims. One normalizes q (and preserves
//! quietness). Another similarly normalizes tones. A third, really
//! just an index on a dictionary column, helps invert a tree-mask hit.
//!
//! The guide uses the `Raw` scalars and the `E.raw` rule declared in
//! `Band.Registry`. It produces requests for Lean to check.

use crate::band_claims::{Atom, Claim, Pack, Session};
use crate::joins::Hint;
use crate::relational_algebra::{Bv, Column, Node, Table, Tm};
use crate::relational_rules::Instance;

const SYM: &str = "E.Sym";
const Q: &str = "E.Raw.Q";
const TONE: &str = "E.Raw.tone";
const MASK: &str = "E.Raw.mask";

fn raw(k: Tm) -> (Tm, Tm) {
    // Link width = spine + two ports + gate
    (k.resize(109), k.extract(109, 18))
}

pub(super) fn register(pack: &mut Pack, i: &Instance) {
    // Schemas without the ray legality rule do not use the guide.
    if !i.schema.rules.contains_key("E.raw") {
        return;
    }

    let f = |name: &str, a: &[Tm]| i.scalars[&format!("Raw.{name}")].at(a);

    let r = Tm::var(1, 1);
    let key = i.schema.key(SYM);
    assert_eq!(key.w(), 127);
    let (k, x) = raw(key);

    // Q and tone normalizations.
    let ty = f("ty", &[k, r]);
    let g = f("g", &[k, r]);
    let q = f("q", &[x, r]);
    let y = f("q'", &[k, r, x]);
    let typed = q.extract(10, 2).eqb(ty);
    let pipes = Tm::all(&[
        typed,
        f("valid", &[y]),
        y.extract(10, 2).eqb(ty),
        q.eqb(f("inverse", &[g, y])),
        f("quiet", &[q]).eqb(f("quiet", &[y])),
    ]);

    let tone_side = |b| {
        let s = f("tone", &[q, b]);
        let t = f("tone", &[y, f("relative", &[g, b])]);
        f("toneAct", &[g, ty, s]).eqb(t).and(s.eqb(f("invTone", &[g, ty, t])))
    };
    let tones = Tm::all(&[typed, tone_side(Tm::bool(false)), tone_side(Tm::bool(true))]);

    let rank = Tm::zero(pack.rank_w());
    for (name, effect) in [(Q, pipes), (TONE, tones)] {
        pack.add(
            name,
            Claim {
                pred: SYM.into(),
                rank,
                priority: 0,
                ix_w: 1,
                valid: Tm::bool(true),
                guard: Tm::bool(true),
                effect,
            },
            move |s| {
                s.call(s.root(), "E.raw", s.ix());
                s.scan(g.app(ty));
                s.scan(q);
            },
        );
    }

    // Positivity index for node marks that test a bit in the mask.
    let masks = i.args.tables["treeMasks"];
    let count = masks.n().div_ceil(1024).max(1);
    let data = masks.data();
    let mut hits = Column::new(34);
    for j in 0..data.len() {
        if data.word(j, 0) != 0 {
            hits.push(&Bv::new(34, j));
        }
    }
    let hits = Table::intern(hits);
    let ix = Tm::var(25, 1);
    let r = ix.resize(1);
    let mask = ix.extract(1, 24);
    let idx = f("q'", &[k, r, x]).resize(10);
    let bit = mask.app(idx);

    pack.add(
        MASK,
        Claim {
            pred: SYM.into(),
            rank,
            priority: 0,
            ix_w: 25,
            valid: mask.ult(Tm::nat(24, count)),
            guard: Tm::bool(true),
            effect: masks.row(bit).not().or(hits.has(bit)),
        },
        move |s| {
            s.scan(mask);
            s.scan(idx);
        },
    );

    // Full retro: no dependencies
    if pack.prev().is_none() {
        for name in [Q, TONE, MASK] {
            pack.custom(name, |_, _, _| vec![]);
        }
    }
}

/// Hints for joining to ray IDs after a successful selector match on E.Sym.
///
/// These methods add activated citations, hints for scalar splitting and
/// sometimes intermediate scans; they do NOT scan the ray ID itself. Expect
/// at that point that the context and selector will be pinned, that the match
/// is derivable (e.g., from an invoked angular rule and activated scalar
/// facts), and that our rank/priority is above (0,0). The ray ID can now
/// make a good next scan. Should separately invoke E.SymStatic.
#[derive(Clone, Copy)]
pub struct Guide {
    q: Tm,
    mask: Tm,
}

impl Guide {
    pub fn new(i: &Instance) -> Self {
        Self { q: i.scalars["Raw.q'"].body, mask: i.scalars["Raw.mask"].body }
    }

    fn use_both(s: &mut Session, a: Atom, name: &str) {
        for r in [false, true] {
            let j = s.cite(a, name, Tm::bool(r));
            s.activate(j);
        }
    }

    pub fn side(self, s: &mut Session, a: Atom, side: Tm) {
        Self::use_both(s, a, TONE);
        s.hint(Hint::Split(side));
    }

    pub(super) fn note(self, s: &mut Session, a: Atom, i: Tm) {
        Self::use_both(s, a, Q);
        for j in 0..2 {
            s.hint(Hint::Split(i.extract(j, 1)));
        }
    }

    pub fn mark(self, s: &mut Session, a: Atom, d: Tm) {
        use Hint::{If, Split};
        assert_eq!(d.w(), 54);

        // The selector has three tags: mark in its narrower sense (a gate
        // bit or a node mark), blocker, zone. All but the gate bit case
        // can benefit from invariance under frame change.
        Self::use_both(s, a, Q);
        let tag = d.resize(2);
        // Split on bits, enabling derivation of tag as a literal.
        s.hint(Split(tag.resize(1)));
        s.hint(Split(tag.extract(1, 1)));

        // Zone. Also split: exact or open?
        let zone = tag.extract(1, 1);
        s.hint(If(zone));
        s.hint(Split(d.extract(46, 1)));

        // Blocker. Split on endpoint, scan pipe there: must be quiet and
        // have one of two left letters.
        let blocker = tag.eqb(Tm::nat(2, 1));
        let i = d.extract(32, 2);
        for j in 0..2 {
            s.hint(If(blocker));
            s.hint(Split(i.extract(j, 1)));
        }
        let (k, x) = raw(a.key());
        let r = i.eqb(Tm::nat(2, 1));
        s.hint(If(blocker));
        s.scan(crate::band_claims::sub(&[k, r, x])(self.q));

        // Gate bit. The default bit index is zero.
        let mark = tag.eqb(Tm::zero(2));
        let wish = d.extract(2, 1);
        s.hint(If(mark));
        s.hint(Split(wish));
        s.hint(If(mark.and(wish)));
        s.hint(Split(d.extract(3, 4).eqb(Tm::zero(4))));

        // Node mark. Split on endpoint. Scan (mask,index) hit.
        let node = mark.and(wish.not());
        let r = d.extract(7, 1);
        s.hint(If(node));
        s.hint(Split(r));
        let j = s.cite(a, MASK, self.mask.at(d).app(r));
        s.hint(If(node));
        s.activate(j);

        // Effect syntax (see above): or (and (ult rank _ ) _).
        let Node::Or(_, membership) = s.query().rules[j].effect.node() else { unreachable!() };
        let Node::And(bound, _) = membership.node() else { unreachable!() };
        let Node::Ult(rank, _) = bound.node() else { unreachable!() };
        s.hint(If(node));
        s.scan(rank);
    }
}
