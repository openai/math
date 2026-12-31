//! Compact proofs for the interval DAG.
//!
//! `both.cover`: one negative claim for all DAG items, in this order:
//! joins; Any terminals; Label terminals; Ray terminals.
//! Terminals via lower-priority claims (one per block).
//! Joins via recursive citation for both children. The checked challenge
//! splits the interval (so same-stamp recursion decreases the measure);
//! two symbolic branches, each closing by a check over join rows.
//!
//! `both.cross`: goal ray pairs by citation of `both.cover`.
//! Provides the Pair-loss hook.

use super::*;
use crate::band_claims::{Builder, Claim, Pack, sub};
use crate::relational_algebra::{Bv, Column, Proof, Table, Thm, Tm, bits};
use register::{SP, Y};

const COVER: &str = "both.cover";
const CROSS: &str = "both.cross";
const SEEN_P: &str = "Both.Seen";
const CROSS_P: &str = "Both.Cross";

const ADDR: I = 24;
const SLOT: I = 24;
const SEL: I = 1 + 12 + 4 + 1 + Y;
const CROSS_W: I = SP + 2 * Y;

fn selector(side: Side, s: Sel) -> I {
    let (sp, r) = ((side >> 1) as I, (side & 1) as I);
    let label = |q: I, d: I| {
        let pipe = q | book().sp[sp][r].t << 10;
        1 | pipe << 1 | d << 13
    };
    match s {
        Sel::Any => 0,
        Sel::Label(q, d) => label(q as I, d as I),
        Sel::Ray(x) => {
            let y = rays()[x as I];
            label(y.q[r], y.gap(r)) | 1 << 17 | (x as I) << 18
        }
    }
}

fn goal_key(g: &Goal) -> I {
    (g.side >> 1) as I | (g.x.min(g.y) as I) << SP | (g.x.max(g.y) as I) << (SP + Y)
}

fn tab(n: I, w: I, f: impl Fn(I) -> I) -> Table {
    Table::lit(Column::from_fn(w, n, |i| Bv::new(w, f(i))))
}

/// Blocks partition [0,n).
const JOIN: I = 0;
const TERMS: [(&str, &str, &str); 3] = [
    ("both.a", "Both.has", "E.NoPort"),
    ("both.b", "Both.label", "N.MemoPair"),
    ("both.c", "Both.ray", "E.MemoSym"),
];

fn block(it: Item) -> I {
    if matches!(it.how, How::Join(..)) {
        JOIN
    } else {
        match it.sel[0] {
            Sel::Any => 1,
            Sel::Label(..) => 2,
            Sel::Ray(..) => 3,
        }
    }
}

#[derive(Clone, Copy)]
struct Items {
    spine: Table,
    lo: Table,
    hi: Table,
    x: Table,
    y: Table,
    rank: Table,
    bounds: [I; 5],
}

impl Items {
    fn key(self, i: Tm) -> Tm {
        Tm::pack(&[
            self.spine.row(i),
            self.lo.row(i).resize(ADDR),
            self.hi.row(i).resize(ADDR),
            self.x.row(i).resize(SEL),
            self.y.row(i).resize(SEL),
        ])
    }
    fn n(self) -> I {
        self.rank.n()
    }
    fn rank(self, i: Tm) -> Tm {
        self.rank.row(i).resize(RANK_W)
    }
    fn joins(self) -> I {
        self.bounds[1]
    }

    fn terminals(self) -> impl Iterator<Item = (I, I, I)> {
        (0..3).filter_map(move |tag| {
            let lo = self.bounds[tag + 1];
            let n = self.bounds[tag + 2] - lo;
            (n > 0).then_some((tag, lo, n))
        })
    }
}

pub(super) fn compact(p: &mut Pack, ports: &interval::Ports, d: Dag) {
    let n = d.items.len();
    if n == 0 {
        return;
    }
    assert!(n <= u32::MAX as I);
    let mut bounds = [0; 5];
    for &it in &d.items {
        bounds[1 + block(it)] += 1;
    }

    for i in 1..5 {
        bounds[i] += bounds[i - 1];
    }
    eprintln!("both: goals {}, cover block offsets {bounds:?}", d.goals.len());

    let mut perm = vec![0u32; n];
    let mut loc = vec![0u32; n];
    let mut next = bounds;
    for (k, &it) in d.items.iter().enumerate() {
        let dst = &mut next[block(it)];
        perm[*dst] = k as u32;
        loc[k] = *dst as u32;
        *dst += 1;
    }
    let get = |i: I| d.items[perm[i] as I];
    let col = |f: fn(Item) -> I| {
        let w = bits(d.items.iter().copied().map(f).max().unwrap());
        tab(n, w, |i| f(get(i)))
    };
    let m = Items {
        spine: tab(n, SP + 1, |i| {
            let z = get(i).side;
            (z >> 1) as I | ((z & 1) as I) << SP
        }),
        lo: col(|t| t.lo as I),
        hi: col(|t| t.hi as I),
        x: col(|t| selector(t.side, t.sel[0])),
        y: col(|t| selector(t.side, t.sel[1])),
        rank: col(|t| t.stamp as I),
        bounds,
    };
    for (tag, lo, n) in m.terminals() {
        let play = tab(n, SLOT, |i| {
            let How::Terminal(port) = get(lo + i).how else { unreachable!() };
            ports.slot(port)
        });
        terminal(p, m, tag, lo, play);
    }

    let child = |right| {
        tab(m.joins(), bits(n), |i| {
            let How::Join(l, r) = get(i).how else { unreachable!() };
            loc[(if right { r } else { l }) as I] as I
        })
    };
    cover(p, m, child(false), child(true));
    cross(p, m, d, &loc);
}

fn claim(pred: &str, n: I, priority: u32, key: Tm, rank: Tm) -> Claim {
    Claim {
        pred: pred.into(),
        ix_w: bits(n),
        valid: ix(n).below(n),
        rank,
        priority,
        guard: Tm::var(key.w(), 0).eqb(key),
        effect: Tm::bool(false),
    }
}

fn ix(n: I) -> Tm {
    Tm::var(bits(n), 1)
}

fn terminal(p: &mut Pack, m: Items, tag: I, lo: I, play: Table) {
    let (name, rule, memo) = TERMS[tag];
    let n = play.n();
    let i = ix(n);
    let w = bits(m.n());
    let j = i.resize(w).add(Tm::nat(w, lo));
    p.add(name, claim(SEEN_P, n, 60, m.key(j), m.rank(j)), move |s| {
        s.scan(i);
        let c = s.call(s.root(), rule, play.row(i));
        s.memo(c.atoms[0], memo);
    });
}

fn cover(p: &mut Pack, m: Items, left: Table, right: Table) {
    let i = ix(m.n());
    p.add(COVER, claim(SEEN_P, m.n(), 61, m.key(i), m.rank(i)), move |s| {
        if m.joins() > 0 {
            let l = left.row(i);
            let r = right.row(i);
            let play = m.key(r).app(m.key(l));
            let c = s.call(s.root(), "Both.join", play);
            s.cite(c.atoms[0], COVER, l);
            s.cite(c.atoms[1], COVER, r);
        }
        for (tag, lo, n) in m.terminals() {
            let local = i.sub(Tm::nat(i.w(), lo)).resize(bits(n));
            s.cite(s.root(), TERMS[tag].0, local);
        }
    });
    p.certify_with(COVER, move |b| certify(m, b));
}

fn certify(m: Items, b: &Builder) -> Thm {
    let mut p = Proof::new(&b.query().hyps());
    let i = b.ix();
    let below = |n| i.ult(Tm::nat(i.w(), n));
    p.le_zero_left(i);
    p.ult_self(b.rank());

    // Refute each block in sequence. Outer proof learns i ≥ next offset.
    let n = m.joins();
    if n > 0 {
        p.disprove::<()>(below(n), |p| {
            let j = p.bound(i, n);
            p.cases(b.calls()[0].witness, |p, right| {
                // In this branch the corresponding citation guard holds.
                let guard = b.query().rules[right as I].guard;
                let ix = Tm::index(n).resize(i.w());
                let test = sub(&[m.key(ix), ix, Tm::bool(right)])(guard);
                p.check_at(n, j, &[], test);
                Ok(())
            })
        })
        .unwrap();
    }
    for (_, lo, n) in m.terminals() {
        p.disprove::<()>(below(lo + n), |p| {
            // Terminal citation at local offset has identical key guard
            // and rank; hence fires.
            p.local_index(i, lo, n);
            Ok(())
        })
        .unwrap();
    }
    p.prove(Tm::bool(false))
}

fn cross(p: &mut Pack, m: Items, mut d: Dag, loc: &[u32]) {
    if d.goals.is_empty() {
        return;
    }
    let stamp = |g: &Goal| d.items[g.item as I].stamp;
    d.goals.sort_unstable_by_key(|g| (goal_key(g), stamp(g), g.item));
    d.goals.dedup_by_key(|g| goal_key(g));

    let n = d.goals.len();
    let keys = tab(n, CROSS_W, |i| goal_key(&d.goals[i]));
    let item = tab(n, bits(m.n()), |i| loc[d.goals[i].item as I] as I);
    let ranks = tab(n, RANK_W, |i| stamp(&d.goals[i]) as I);

    let i = ix(n);
    p.add(CROSS, claim(CROSS_P, n, 62, keys.row(i), ranks.row(i)), move |s| {
        s.scan(i);
        let j = item.row(i);
        let c = s.call(s.root(), "Both.seen", m.key(j));
        s.cite(c.atoms[0], COVER, j);
    });
    p.on_group("E.Pair", "E.RootBothProof", move |s, a| {
        let b = s.project(a, "Both.pair")[0];
        s.cite_dynamic(b, CROSS, keys.rank(Tm::var(CROSS_W, 0)));
    });
}
