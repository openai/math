//! Arrive at a candidate row and verify its edge-independent filters.
//!
//! The relations are:
//! * task list (for whitelist activation),
//! * JWL edge list (validate all labels),
//!   including duplication across periods where still alive,
//! * geometry list (tiny),
//! * sparse positive layers × matching geometry (candidate rows).
//!
//! Costs don't involve the full layer × edge product.

use super::*;

impl Mode {
    fn values(self) -> [Tm; 10] {
        [
            self.kind,
            self.x,
            self.slots[0],
            self.slots[1],
            self.gaps[0],
            self.gaps[1],
            self.left[0],
            self.left[1],
            self.right[0],
            self.right[1],
        ]
    }
}

impl Geometry {
    pub(super) fn new() -> Self {
        let gs = geom();
        let mut address = vec![0; 1 << (3 * GAP + 2)];
        let mut modes = vec![];
        for (i, g) in gs.iter().enumerate() {
            address[(g.kind << (3 * GAP)) + (g.x << (2 * GAP)) + (g.y << GAP) + g.g] = i;

            let (l, a) = g.left();
            let (r, b) = g.right();
            modes.push([g.kind, g.x, g.y, shift(g.y), g.g, shift(g.g), l, a, r, b]);
        }
        let mode =
            array::from_fn(|j| table(if j == 0 { 2 } else { GAP }, modes.iter().map(|v| v[j])));
        Geometry { mode, address: table(bits(gs.len()), address) }
    }

    pub(super) fn at(&self, i: Tm) -> Mode {
        let [kind, x, y, z, g, d, l, a, r, b] = self.mode.map(|m| m.row(i));
        Mode { kind, x, slots: [y, z], gaps: [g, d], left: [l, a], right: [r, b] }
    }

    fn domain(self_: Mode) -> Tm {
        Tm::pack(&[self_.gaps[0], self_.slots[0], self_.x, self_.kind])
    }

    /// Having valid slots and gap constraints (positives from pair
    /// facts in the query), get an exact cursor on our small list.
    fn cases(&self, e: &mut Engine, m: Mode) -> Step<Rel> {
        let domain = Self::domain(m);
        let i = self.address.row(domain);
        let a = self.at(i);
        let n = self.mode[0].n();

        let r = e.scan(domain)?;
        let r = e.tighten(&r)?;
        let equal = Tm::all(
            &a.values().into_iter().zip(m.values()).map(|(x, y)| x.eqb(y)).collect::<Vec<_>>(),
        );
        infer(e, &r, i.below(n).and(equal))?;

        // All geometry rows (the previous relation could be smaller).
        all(e, i, n)
    }
}

/// Like e.learn but don't record as persistent cone fact.
fn infer(e: &mut Engine, r: &Rel, t: Tm) -> Step {
    let pos = e.locate(r, &[t])?[0];
    e.assert_pos(r, pos);
    assert!(e.proof().knows(t));
    e.alive()
}

/// All possible indices, already in the correct width.
fn all(e: &mut Engine, i: Tm, n: usize) -> Step<Rel> {
    e.rel(Frame::new(n, i, vec![Tm::index(n)]), vec![i])
}

impl Cursor {
    /// Original JWL edges (indexed by src), copied to each period
    /// where alive at the beginning. Output order page then date
    /// (stable), position = new Cover edge index.
    pub(super) fn expand(&self, c: &Code, e: &mut Engine) -> Step<Rel> {
        // Activate JWL.
        let rule = e.query().rules[0];
        let ix = self.row.ix;
        let tasks = all(e, ix, c.n)?;
        e.learn(&tasks, self.row.mode.x.below(12))?;
        infer(e, &tasks, rule.guard)?;
        e.record(rule.effect)?;

        let now = c.now(ix);
        let start = c.calendar.start.row(c.region(ix));
        let date = c.dates.row(self.src);
        let fact = self.src.below(c.edges.n()).and(now.ult(date));
        e.touch(&[fact])?;
        assert!(e.proof().knows(fact));
        infer(e, &tasks, now.ult(start).not())?;
        e.proof().le_lt_trans(start, now, date);

        let pages = e.range(self.row.page(c), 1 << PAGE)?;
        let src = all(e, self.src, c.edges.n())?;
        let join = e.join_range(&pages, &src, &[c.sp(ix), self.row.mode.slots[0]], start, date)?;

        let f = join.frame();
        let mut cols = f.cols().to_vec();
        let mut terms = join.terms().to_vec();
        cols.push(Tm::index(f.n()));
        terms.push(f.i());
        e.rel(f.with(cols), terms)
    }
}

impl Check<'_> {
    /// Validate page and all labels on the edge relation.
    pub(super) fn edges(&self, e: &mut Engine, rel: &Rel) -> Step {
        let cover = &self.plan.cover;
        let edge = self.edge;
        assert_eq!(cover.nedges(), rel.n());
        let row = self.cur.row;
        let page = row.page(self.c);
        let [ys, zs] = row.mode.slots;

        let next = table(GAP, (0..16).map(shift));
        e.learn(rel, ys.below(12).and(zs.eqb(next.row(ys))))?;

        let mut facts = vec![page.eqb(cover.edge_shape(edge)), self.plan.used.row(page)];
        for j in 0..COUNT {
            let label = cover.label(edge, j);
            let b = block(label);

            if j < 4 {
                facts.push(label.eqb(self.cur.labels[j]));
                if j >= 2 {
                    let y = self.cur.rays[j - 2];
                    facts.push(y.eqb(self.ray(j, page, label)));
                    facts.push(label.eqb(self.label_for(j, page, y)));
                }
            } else if j == DATE {
                facts.push(self.plan.dates.get(page, label).eqb(self.c.dates.row(self.cur.src)));
            } else {
                let exc = self.plan.exceptions.get(page, label);
                facts.push(
                    label.eqb(Tm::zero(label.w())).or(self.cur.rays[0]
                        .eqb(exc.resize(RAY))
                        .and(self.cur.rays[1].eqb(exc.extract(RAY, RAY)))),
                );
            }
            facts.push(self.block_top(page, j).ult(b).not());
        }
        infer(e, rel, Tm::all(&facts))
    }

    /// One-column relation on sparse layer indices and one on geometry
    /// indices; the shared anchor slot and the selected positive
    /// layer must match.
    fn candidates(&self, e: &mut Engine) -> Step<Rel> {
        let c = self.c;
        let row = self.cur.row;
        let geometry = self.geo.cases(e, row.mode)?;

        let sub = row.mode.selected();
        let key = row.ix.app(sub);
        e.proof().project(row.ix, sub);
        let layer = all(e, c.keys.rank(key), c.keys.n())?;

        let k = c.keys.row(layer.pos(0));
        let ix = k.extract(SUBKEY, bits(c.n));
        let m = self.geo.at(geometry.pos(0));
        let join =
            e.eqjoin(&layer, &geometry, c.slot(ix).app(k.resize(SUBKEY)), m.x.app(m.selected()))?;

        // Columns ix, geometry index, positive pointer.
        Ok(join.map(&[ix, join.pos(1), c.pointers.row(join.pos(0))]))
    }

    pub(super) fn row(&self, r: &Rel) -> Row {
        Row { ix: r.pos(0), mode: self.geo.at(r.pos(1)), pos: r.pos(2) }
    }

    /// Drop skipped pages and full allowances; complete the entirely
    /// row-local checks that packet index and page are valid.
    pub(super) fn rows(&self, e: &mut Engine) -> Step<Rel> {
        let c = self.c;
        let r = self.candidates(e)?;
        let row = self.row(&r);
        let page = row.page(c);

        let test = self
            .plan
            .used
            .row(page)
            .and(row.allow(c, LEFT).full().not())
            .and(row.allow(c, RIGHT).full().not());
        let cond = r.frame().expr(e.proof(), test);
        let f = r.frame().restrict(e.proof(), cond);
        assert_eq!(f.n(), self.plan.packets.n());

        let mut cols = f.cols().to_vec();
        let mut terms = r.terms().to_vec();
        cols.push(self.plan.packets.row(Tm::index(f.n())));
        terms.push(self.plan.packets.row(f.i()));
        let rows = e.rel(f.with(cols), terms)?;

        let pkt = rows.pos(3);
        let cover = &self.plan.cover;
        e.assert_pos(&rows, pkt.below(cover.npackets()).and(cover.packet_shape(pkt).eqb(page)));
        Ok(rows)
    }
}

impl Check<'_> {
    /// Ray for a local label (only relevant at labels on a JWL edge).
    pub(super) fn ray(&self, j: usize, page: Tm, label: Tm) -> Tm {
        let region = page.extract(GAP, REGION);
        let mut slot = page.resize(GAP);
        if j == LATE {
            let next = table(GAP, (0..16).map(shift));
            slot = next.row(slot);
        }
        self.c.layout.decode.get(region.app(slot), label)
    }

    pub(super) fn label_for(&self, _j: usize, page: Tm, y: Tm) -> Tm {
        let period = page.extract(GAP, REGION).extract(SP, PERIOD);
        self.c.layout.encode.row(y.app(period))
    }
}
