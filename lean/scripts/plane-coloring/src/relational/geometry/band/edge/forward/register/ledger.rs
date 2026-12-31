//! Negative ledgers and atom hooks for link predicates.
//!
//! Compressed ledger keys use two gate bits: positive and negative (wish 0).
//! Solver logs use canonical ports, even at roots (`g = id`).
//!
//! Three kinds of stored rows, up to spine, gate, and symbol:
//!
//! * 0: left half (including root).
//! * 1: right half (not root).
//! * 2: full (no root).
//!
//! Within half-row address space (for a fixed index 0 or 1 and spine,
//! and symbol in the Sym case), unconditional bans apply to the
//! entire subtree of a port in the context tree. To define this,
//! expand each node into canonical ports (group cosets).
//! The parent of such a port has predictable coset at the parent node,
//! since the subgroups shrink with descent. Use inclusive preorder
//! intervals on the expanded tree. Put gate *below* the port, so an
//! unconditional ban can apply for any gate value. Gate-positive
//! (or negative) bans are only logged after splitting ends and used
//! with matching ports. Full-row bans are only needed on exact port
//! pairs. Thus the addresses:
//!
//!     high ... low
//!     sp [, y]  kind  first-port  [second-port]  gate
//!
//! On any atom, try three addresses: via left half, via right half,
//! and its own. Projection to a stored ban uses a single step of
//! coarsening (`HasLower`/`SymLower`), via the ledger's dynamic citation;
//! the logical burden is not on proving this address calculation.

use super::*;
use crate::band_claims::{Atom, Ledger};
use crate::relational_algebra::bits as width;

const GI: I = 11;

struct Expansion {
    w: I,
    begin: Table,
    slot: Table,
    span: Table,
}

impl Expansion {
    fn new(f: &NodeData) -> Self {
        let mut sets = vec![];
        let mut ix = vec![];
        let mut base = vec![];
        let mut n = 0;
        let mut k = 0;
        for e in &f.entries {
            if e.grp == sets.len() {
                let cos = Coset::new(e.t, &e.sym);
                let mut inv = vec![0; 2048];
                for &g in &ty(e.t).sym {
                    inv[g.0] = cos.gs.iter().position(|&h| h == cos.norm(g)).unwrap();
                }
                sets.push(cos.gs);
                ix.push(inv);
            }
            base.push(n);
            let len = sets[e.grp].len();
            n += len;
            k = k.max(len);
        }
        eprintln!("{} canonical ports", n);

        // Number in preorder.
        let mut size = vec![1; n];
        let mut parent = vec![n; n];
        for (i, e) in f.entries.iter().enumerate().rev() {
            if let Some(j) = e.parent {
                assert!(j < i);
                for (l, g) in sets[e.grp].iter().enumerate() {
                    let p = base[j] + ix[f.entries[j].grp][g.0];
                    parent[base[i] + l] = p;
                    size[p] += size[base[i] + l];
                }
            }
        }
        let mut next = vec![0; n + 1];
        let w = width(n - 1);
        let span = Table::lit(Column::from_fn(2 * w, n, |i| {
            let p = parent[i];
            let tin = next[p];
            next[p] += size[i];
            next[i] = tin + 1;
            Bv::new(w, next[p] - 1).app(&Bv::new(w, tin))
        }));
        assert_eq!(next[n], n);

        let g = width(ix.len() - 1);
        let s = width(k - 1);
        let slot =
            Table::lit(Column::from_fn(s, ix.len() * 2048, |j| Bv::new(s, ix[j >> 11][j & 2047])));
        let begin = Table::lit(Column::from_fn(w + g, f.entries.len(), |i| {
            Bv::new(g, f.entries[i].grp).app(&Bv::new(w, base[i]))
        }));
        Self { w, begin, slot, span }
    }

    fn interval(&self, ctx: Tm, g: Tm) -> (Tm, Tm) {
        let w = self.w;
        let bg = self.begin.row(ctx);
        let group = bg.extract(w, bg.w() - w);
        let offset = self.slot.row(group.app(g)).resize(w);
        let pair = self.span.row(bg.resize(w).add(offset));
        (pair.resize(w), pair.extract(w, w))
    }

    fn define(&self, p: &mut Pack, pred: &str, rule: &str, tail: I) {
        let k = Tm::var(LINK + tail, 0);
        let short = Tm::var(CODE + tail, 0);
        let decode = Tm::pack(&[
            short.resize(ENDS),
            short.extract(ENDS, 1).resize(16),
            short.extract(ENDS + 1, 1).resize(16),
            short.extract(CODE, tail),
        ]);

        // Kind.
        let mut root = vec![];
        let mut t = vec![];
        for offset in [SP, SP + PORT] {
            let ctx = k.extract(offset, CTX);
            root.push(ctx.ult(Tm::nat(CTX, 4)));
            t.push(self.interval(ctx, k.extract(offset + CTX, GI)));
        }
        let full = root[0].or(root[1]).not();
        let right = root[0].and(root[1].not());
        let prefix = Tm::pack(&[right, full, k.extract(LINK, tail), k.resize(SP)]);

        // Address tail:
        // (half) zeros, position(main port), gate
        // (full) position(second), position(first), gate
        let extra = full.mux(t[1].0, Tm::zero(self.w));
        let tin = right.mux(t[1].0, t[0].0);
        let last = right.mux(t[1].1, t[0].1);
        let gate = k.extract(ENDS + 16, 1).app(k.extract(ENDS, 1));
        let any = gate.eqb(Tm::zero(2));
        let lo = prefix.app(extra).app(tin).app(gate);
        let end = any.and(full.not()).mux(last, tin);
        let hi = prefix.app(extra).app(end).app(any.mux(Tm::ones(2), gate));

        p.ledger(
            pred,
            Ledger {
                pred: pred.into(),
                decode: (short.w(), decode),
                addr: lo,
                lo,
                hi,
                project: Some((rule.into(), Tm::var(k.w(), 1).resize(LINK))),
                priority: 1,
                group: None,
            },
        );
    }
}

/// Cite both half addresses plus the key's own address.
/// (Root contexts numbered by type; preorder separates them.)
fn block(s: &mut Session, a: Atom, pred: &str, types: Table) {
    let k = s.pack().schema().key(pred);
    let ts = types.row(k.resize(SP));
    for r in [1, 0] {
        let p = SP + r * PORT;
        let root = ts.extract(r * 2, 2).resize(PORT);
        let tail = k.extract(p + PORT, k.w() - p - PORT);
        let half = tail.app(root).app(k.resize(p));
        s.cite_ledger_via(a, pred, half);
    }
    s.cite_ledger(a, pred);
}

/// Project to each endpoint.
fn nodes(s: &mut Session, a: Atom, rule: &str) {
    for r in [false, true] {
        let ns = s.call(a, rule, Tm::bool(r)).atoms;
        s.invoke_all(ns);
    }
}

pub(super) fn register(p: &mut Pack, n: &NodeData) {
    let e = Expansion::new(n);
    e.define(p, HAS, "E.HasLower", 0);
    e.define(p, SYM, "E.SymLower", Y);
    let types = Table::lit(Column::from_fn(4, book().sp.len(), |i| {
        Bv::new(4, book().sp[i][0].t | book().sp[i][1].t << 2)
    }));

    p.project("E.SymStatic");
    p.project("E.sym_facts");
    p.project("E.pair_facts");
    p.on("E.Pair", |s, a| nodes(s, a, "E.PairNode"));
    p.project("E.beat_facts");
    p.project("E.Beat.node");

    // Ledger and projected negatives are useful even when positivity
    // is supplied elsewise. The Has key tends to get repeated heavily.
    const CACHE: &str = "E.NoPort";
    p.memo(CACHE, HAS, 10, move |s| {
        s.scan(s.ix());
        let a = s.root();
        nodes(s, a, "E.HasNode");
        block(s, a, HAS, types);
    });
    p.on(HAS, |s, a| {
        for r in [false, true] {
            s.call(a, "E.HasNode", Tm::bool(r));
        }
        s.memo(a, CACHE);
    });

    // For factoring a proof through exclusions at each endpoint.
    for (name, r) in [("E.Half0", false), ("E.Half1", true)] {
        p.memo(name, SYM, 10, move |s| {
            s.scan(s.ix());
            let a = s.root();
            let ns = s.call(a, "E.SymNode", Tm::bool(r)).atoms;
            s.invoke_all(ns);
            s.cite_ledger(a, SYM);
        });
    }

    p.memo("E.MemoSym", SYM, 15, |s| {
        s.scan(s.ix());
        s.invoke(s.root());
    });

    p.on(SYM, move |s, a| {
        nodes(s, a, "E.SymNode");
        block(s, a, SYM, types);
    });
}
