//! Certificate generation for the compact Arc claim.

use super::*;
use crate::joins::factor::{Engine, Rel, Step};
use crate::relational_algebra::{Node, Table};
use std::{cell::OnceCell, rc::Rc};

mod rel;
mod script;

// In compact mode we replace the proof planner. Relay the vocabulary of
// terms from building the query to scripting the proof; recomputing it
// would also do (same terms, using interning even of our small LUT).
pub(super) fn handler<'a>(p: &mut Pack<'a>, syn: Syntax) -> impl Fn(&mut Session, Tm) + use<> {
    let cache = Rc::new(OnceCell::<Problem>::new());
    if p.prev().is_some() {
        let cache = cache.clone();
        p.certify_with_dynamic(LOSS, move |b| {
            crate::joins::factor::prove_dynamic(b.query(), |e| cache.get().unwrap().prove(e))
        });
    }
    move |s, t| {
        let _ = cache.set(Problem::build(s, t, &syn));
    }
}

/// A blocker is a negative dynamic citation on an atom with the given key.
/// There may be several citations or none (empty Memo). Inputs: key,
/// true, stamp. 'rules' are dynamic rule indices.
struct Blocker {
    key: Tm,
    rules: std::ops::Range<usize>,
}
impl Blocker {
    fn new(s: &mut Session, atom: crate::band_claims::Atom, claims: &[&str], parts: &[Tm]) -> Self {
        let offset = s.query().rules.len();
        for c in claims {
            s.memo(atom, c);
        }
        Self { key: Tm::pack(parts), rules: offset..s.query().rules.len() }
    }
}

// Terms concerning one endpoint.
struct End {
    side: Tm,
    port: Tm,
    u: Tm, // pipe of x
    v: Tm, // pipe of y

    node: Blocker,
    pivot: Blocker,
    dyad: Blocker,
    half: Blocker,

    mask: Tm, // trimmed gap mask incorporating static test at this end
}

struct Problem {
    loss_ix: Tm,
    n: usize,
    input: Attr,
    sp: Tm,
    zx: Tm,
    rank: Tm,

    // Arc response
    y: Tm,
    delta: Tm,
    i: Tm,
    y_sp: Tm,
    zy: Tm,

    // Hit test on (pool,i), key=value, and ok
    pool: Tm,
    hit: Tm,
    key: Tm,
    value: Tm,
    ok: Tm,

    shape: Shape,
    has_final: Tm,

    leader: End,
    follower: End,

    root: Blocker,
    root_pair: Blocker,
    full: Blocker,
}

struct Shape {
    // Four terms mode,twice,zx,zy determine gap possibilities
    dims: [Tm; 4],
    fits: Tm,
    mask: Tm,
    has: Tm, // true whenever fits for delta<12
}

impl Shape {
    fn new(syn: &Syntax, dims: [Tm; 4], delta: Tm) -> Self {
        // Small LUT: instead of a literal table, just 12 copies of
        // fits as a computed table.
        let idx = Tm::index(1 << 12);
        let fields = [idx.resize(3), idx.extract(3, 1), idx.extract(4, 4), idx.extract(8, 4)];
        let f = |fields: [Tm; 4], d| {
            let [a, b, c, e] = fields;
            syn.app("fits", &[a, b, c, e, d])
        };
        let tab = Table::map(
            1 << 12,
            Tm::pack(&(0..12).map(|d| f(fields, Tm::nat(4, d))).collect::<Vec<_>>()),
        );
        let mask = tab.row(Tm::pack(&dims));
        Self { dims, fits: f(dims, delta), mask, has: syn.app("has", &[mask, delta]) }
    }
}

impl Problem {
    fn build(s: &mut Session, t: Tm, syn: &Syntax) -> Self {
        if s.pack().prev().is_some() {
            s.config().max_rows = 100_000_000;
        }
        let c = s.call(s.root(), "AC.arc", t);
        let pair = c.atoms[0];
        let y = c.witness.resize(Y);
        let delta = c.witness.extract(Y, GAP);
        let i = c.witness.extract(Y + GAP, IDX);
        let ok_sym = s.project(pair, "E.pair_facts")[1];
        s.project(ok_sym, "E.SymStatic");

        // Ledger representation as for `retro`: row t supplies play;
        // right side of the guard equality supplies key. We need
        // formulas in the loss index for single-column evaluation.
        let Node::Row(pay, _) = t.node() else { unreachable!() };
        let Node::Eq(_, kx) = s.claim().guard.node() else { unreachable!() };
        let input = syn.attr(kx, t);
        let Attr { k, x, mode, twice, query, .. } = input;
        let pool = query.resize(25);
        let sp = k.resize(SP);
        let a = mode.extract(2, 1).mux(mode.resize(1), k.extract(SP, CTX).ult(Tm::nat(CTX, 4)));
        let y_sp = syn.app("sp", &[y]);
        let zx = syn.app("zone", &[x]);
        let zy = syn.app("zone", &[y]);
        let shape = Shape::new(syn, [mode, twice, zx, zy], delta);

        // Also on the full Pack: hints for using default planner
        // (optional; generally not efficient).
        for r in c.guarded {
            s.activate(r);
        }
        for j in 0..MODE {
            s.hint(crate::joins::Hint::Split(t.extract(j, 1)));
        }
        s.hint(crate::joins::Hint::Split(a));
        s.scan(i);
        s.scan(y);

        let e = s.call(ok_sym, "E.SymSlice", Tm::zero(3));
        let root = Blocker::new(s, e.atoms[0], &[NEG], &[syn.app("core", &[y_sp]), y]);

        let mut end = |side, old_mask| {
            let fact = s.call(ok_sym, "AC.pivot", side);
            let cross = s.call(pair, "E.pair_port", side);
            let port = syn.app("port", &[k, side]);
            let u = syn.app("q", &[x, side]);
            let v = syn.app("q", &[y, side]);
            let lane = syn.app("half", &[sp, side, port]);
            let row = port.resize(CTX);
            let g = port.extract(CTX, PORT - CTX);
            let q = |u| syn.app("act", &[g, u]);
            let gap = |d| syn.app("gap", &[g, d]);
            let o = syn.app("middle", &[sp, side]);
            let r = syn.app("fromPivot", &[zy, side]);
            let node = Blocker::new(s, fact.atoms[1], &[NODE], &[row, q(v)]);
            let pivot = Blocker::new(s, fact.atoms[0], &[DYAD], &[row, q(o), gap(r), q(v)]);
            let dyad = Blocker::new(s, cross.atoms[0], &[DYAD], &[row, q(u), gap(delta), q(v)]);
            let half = Blocker::new(s, fact.atoms[2], &HALF, &[lane, y]);

            s.call(pair, "AC.trim", Tm::pack(&[side, old_mask]));
            let mask = old_mask.and(syn.app("dyad", &[u, v]));
            End { side, port, u, v, node, pivot, dyad, half, mask }
        };
        let leader = end(a, shape.mask);
        let follower = end(a.not(), leader.mask);
        let full = Blocker::new(s, ok_sym, &[NEG], &[k, y]);
        let slice = s.call(pair, "E.PairSlice", Tm::zero(3));
        let root_pair =
            Blocker::new(s, slice.atoms[0], &[COARSE], &[syn.app("core", &[sp]), x, delta, y]);

        Self {
            loss_ix: s.ix(),
            n: pay.n(),
            input,
            sp,
            zx,
            rank: s.rank(),
            y,
            delta,
            i,
            y_sp,
            zy,
            pool,
            hit: syn.app("hit", &[pool, i]),
            key: syn.app("key", &[query, i]),
            value: syn.app("value", &[mode, y]),
            ok: syn.app("ok", &[mode, y]),
            shape,
            has_final: syn.app("has", &[follower.mask, delta]),
            leader,
            follower,
            root,
            root_pair,
            full,
        }
    }
}
