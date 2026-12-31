//! From the four arc constraints to rectangle membership.

use super::*;

/// Registry of graph domains and endpoint-fibre sets.
#[derive(Clone, Copy)]
pub(super) struct Arcs {
    pub dom: Table,  // ID of weighted set of endpoints
    pub via: Table,  // sorted key(graph ID, endpoint pipe)
    pub near: Table, // fibre, ID of weighted set of middles
}

impl Arcs {
    fn new(d: &dict::Dict, w: I) -> Self {
        let dom = tab(d.graphs.len(), w, |i| d.graphs[i].dom);
        let rows: Vec<_> = d
            .graphs
            .iter()
            .enumerate()
            .flat_map(|(g, a)| a.near.iter().map(move |(&q, &s)| (g, q, s)))
            .collect();
        Self {
            dom,
            via: tab(rows.len(), dom.bits() + PIPE, |i| (rows[i].0 << PIPE) | rows[i].1),
            near: tab(rows.len(), w, |i| rows[i].2),
        }
    }

    /// Intermediate condition. Used for a directed incidence of a
    /// realized bar, going from a diagonal endpoint to a middle.
    pub fn edge(self, e: Entries, graph: Tm, x: Tm, y: Tm, t: Tm) -> Tm {
        let i = self.via.rank(graph.app(x));
        e.live(self.dom.row(graph), x, t).and(e.live(self.near.row(i), y, t))
    }
}

/// Column of slots, one per context
#[derive(Clone, Copy)]
pub(super) struct Slot {
    pub bar: Table,
    pub graph: Table,
}

pub(super) struct Meta {
    pub arcs: Arcs,
    pub cover: Cover,
    pub start: Table,
    pub slots: [[Vec<Slot>; 2]; 2],
    /// per leg: endpoint-domain set ID
    dom: [Table; 2],
    /// per set: upper bound on expiry
    max: Table,
}

impl Meta {
    pub fn new(d: &dict::Dict, cover: Cover) -> Self {
        let arcs = Arcs::new(d, cover.entry.w());
        let n = d.ctxs.len();
        let m = d.slots();
        let slots = from_fn(|r| {
            from_fn(|j| {
                (0..m)
                    .map(|k| {
                        let s = |i: I| {
                            let v = &d.ctxs[i].legs[r].slots[j];
                            v[k.saturating_sub(m - v.len())]
                        };
                        Slot {
                            bar: tab(n, BAR, |i| s(i).bar),
                            graph: tab(n, arcs.dom.bits(), |i| s(i).graph),
                        }
                    })
                    .collect()
            })
        });
        Self {
            arcs,
            cover,
            start: tab(n, RANK_W, |i| d.ctxs[i].start),
            slots,
            dom: from_fn(|r| tab(n, cover.entry.w(), |i| d.ctxs[i].legs[r].dom)),
            max: tab(d.sets.max.len(), RANK_W, |i| d.sets.max[i]),
        }
    }

    /// If set alive at t, learn its max > s where s ≤ t.
    fn max_after(&self, p: &mut Proof, set: Tm, q: Tm, s: Tm, t: Tm) {
        let e = self.cover.entry;
        let n = e.set.n();
        let i = Tm::index(n);
        let x = e.rank(set, q);
        p.check(n, x, le(e.until.row(i), self.max.row(e.set.row(i))));
        p.le_lt_trans(s, t, e.until.row(x));
        p.lt_le_trans(s, e.until.row(x), self.max.row(set));
    }
}

#[derive(Clone, Copy)]
pub(super) struct Pattern {
    pub c: Tm,
    pub t: Tm,
    pub sq: Tm,
    pub z: Tm,
    pub end: [Tm; 2],
    pub mid: [Tm; 2],
}

impl Pattern {
    fn generic(w: I) -> Self {
        let [c, t, sq, z, a, b, x, y] = vars([w, RANK_W, SQ, ZONE, PIPE, PIPE, PIPE, PIPE]);
        Self { c, t, sq, z, end: [a, b], mid: [x, y] }
    }

    pub fn apply(self, p: &mut Proof, th: Thm) {
        p.use_thm(
            th,
            &[self.c, self.t, self.sq, self.z, self.end[0], self.end[1], self.mid[0], self.mid[1]],
        );
    }
}

impl Meta {
    fn hyps(&self, s: Pattern) -> Vec<Tm> {
        let mut hs = vec![
            s.c.below(self.start.n()),
            le(self.start.row(s.c), s.t),
            self.cover.contexts.row(s.c).eqb(s.sq.app(s.z)),
        ];
        for r in 0..2 {
            for j in 0..2 {
                for slot in &self.slots[r][j] {
                    hs.push(self.arcs.edge(
                        self.cover.entry,
                        slot.graph.row(s.c),
                        s.end[r],
                        s.mid[j],
                        s.t,
                    ));
                }
            }
        }
        hs
    }

    fn goal(&self, s: Pattern) -> Tm {
        let r = self.cover.rect;
        let k = r.key.rank(s.sq.app(s.z).app(s.end[0]).app(s.end[1]));
        Tm::all(&[
            k.below(r.key.n()),
            r.sq.row(k).eqb(s.sq),
            r.zone.row(k).eqb(s.z),
            r.diag.row(k).eqb(self.cover.diagonal.row(s.c)),
            r.q[0].row(k).eqb(s.end[0]),
            r.q[1].row(k).eqb(s.end[1]),
            self.cover.entry.live(r.set[0].row(k), s.mid[0], s.t),
            self.cover.entry.live(r.set[1].row(k), s.mid[1], s.t),
        ])
    }
}

// Intermediate: table of possible diagonal endpoints. Keys context +
// endpoint pipe. At each row we have two constraints on middles.
struct End {
    ctx: Table,
    q: Table,
    set: [Table; 2],
    cursor: Tm,
}

impl Meta {
    fn end(&self, meets: Meets, p: &mut Proof, s: Pattern, r: I) -> End {
        let e = self.cover.entry;
        let dom = self.dom[r];
        let slots = &self.slots[r];

        // Take the graph domains together and deduce membership
        // in the full endpoint-domain set.
        let c = Tm::index(dom.n());
        let mut b = meets.batch(dom.n());
        let sets =
            from_fn(|j| b.fold(slots[j].iter().map(|slot| self.arcs.dom.row(slot.graph.row(c)))));
        let result = b.meet(sets);
        p.check(dom.n(), s.c, b.valid().and(result.eqb(dom.row(c))));
        b.learn(p, s.c, s.end[r], s.t);

        // Whence the pipe at s.end is on the list and alive at context.start
        let member = e.rank(dom.row(s.c), s.end[r]);
        p.le_lt_trans(self.start.row(s.c), s.t, e.until.row(member));
        let join = crate::relational_algebra::eqjoin(dom, e.set, I::MAX).unwrap();
        let z = join.prove(p, s.c, member);
        let i = Tm::index(join.n());
        let mask = Table::map(
            join.n(),
            self.start.row(join.left().row(i)).ult(e.until.row(join.right().row(i))),
        );
        let f = crate::relational_algebra::filter(mask);
        p.unfold(mask, z);
        let row = f.prove(p, z);

        let n = f.n();
        let i = Tm::index(n);
        let z = f.proj().row(i);
        let ctx = Table::map(n, join.left().row(z));
        let q = Table::map(n, e.q.row(join.right().row(z)));
        p.unfold(ctx, row);
        p.unfold(q, row);

        // At each row the fibre of an arc is now addressable.
        // Intersect for all orientations on a given bar.
        let set = from_fn(|j| {
            let mut b = meets.batch(n);
            let out = b.fold(slots[j].iter().map(|slot| {
                let g = slot.graph.row(ctx.row(i));
                let via = self.arcs.via.rank(g.app(q.row(i)));
                self.arcs.near.row(via)
            }));
            let table = Table::intern(Table::map(n, out).data());
            p.check(n, row, b.valid().and(out.eqb(table.row(i))));
            b.learn(p, row, s.mid[j], s.t);
            table
        });
        End { ctx, q, set, cursor: row }
    }

    pub fn prove(&self, d: &dict::Dict) -> Thm {
        let meets = Meets::new(d, self.cover.entry);
        let rect = self.cover.rect;
        let s = Pattern::generic(self.start.bits());
        let mut p = Proof::new(&self.hyps(s));

        let a = self.end(meets, &mut p, s, 0);
        let b = self.end(meets, &mut p, s, 1);
        let join = crate::relational_algebra::eqjoin(a.ctx, b.ctx, I::MAX).unwrap();
        let row = join.prove(&mut p, a.cursor, b.cursor);
        let n = join.n();

        // Cell: row addresses the two diagonal endpoints. It
        // gives two meets, the final weighted sets for both middles.
        // If both can be alive, ensure we output a rectangle.
        let x = Tm::index(n);
        let i = join.left().row(x);
        let k = join.right().row(x);
        let c = a.ctx.row(i);
        let ctx = self.cover.contexts.row(c);
        let start = self.start.row(c);

        let viable: [_; 2] = from_fn(|j| {
            let mut m = meets.batch(n);
            let r = m.meet([a.set[j].row(i), b.set[j].row(k)]);
            p.check(n, row, m.valid());
            m.learn(&mut p, row, s.mid[j], s.t);
            self.max_after(&mut p, r.at(row), s.mid[j], self.start.row(s.c), s.t);
            (r, start.ult(self.max.row(r)))
        });
        let here = viable[0].1.and(viable[1].1);
        let qa = a.q.row(i);
        let qb = b.q.row(k);
        let o = rect.key.rank(ctx.app(qa).app(qb));
        p.check(
            n,
            row,
            implies(
                here,
                Tm::all(&[
                    o.below(rect.key.n()),
                    rect.sq.row(o).eqb(ctx.extract(ZONE, SQ)),
                    rect.zone.row(o).eqb(ctx.extract(0, ZONE)),
                    rect.diag.row(o).eqb(self.cover.diagonal.row(c)),
                    rect.q[0].row(o).eqb(qa),
                    rect.q[1].row(o).eqb(qb),
                    rect.set[0].row(o).eqb(viable[0].0),
                    rect.set[1].row(o).eqb(viable[1].0),
                ]),
            ),
        );
        p.project(s.sq, s.z);
        p.prove(self.goal(s))
    }
}
