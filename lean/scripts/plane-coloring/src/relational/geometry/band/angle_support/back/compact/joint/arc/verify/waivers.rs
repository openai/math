//! Check packet waivers.
//!
//! If the packet waives the actual edge by a given label, its bitmap
//! must have a particular bit set. We can then look at requests of the
//! form (candidate row × one of the local label blocks), rather than
//! pairing rows with all edges. Compute residual bitmaps after removing
//! simple allowances; the cursor bit must still be there.
//!
//! * Signature label: no residuals.
//! * Ray label: residuals justify a negative reason on the corresponding
//!   leg. See `neg`.
//! * Date label: all set bits justify expiration.
//! * Exceptional edge label: negative reason on the adjacent pair.
//!
//! The packet-cover theorem completes this by verifying (also in
//! bit-parallel form) that the waivers indeed cover everything.

use super::*;

impl Check<'_> {
    fn label(&self, j: usize) -> Tm {
        self.plan.cover.label(self.edge, j)
    }
    fn column(&self, j: usize) -> Tm {
        self.label(j).resize(BITS)
    }

    pub(super) fn block_top(&self, page: Tm, j: usize) -> Tm {
        let n = self.plan.cover.words(page, j);
        n.sub(Tm::nat(n.w(), 1))
    }

    pub(super) fn waivers(&self, ctx: &Context, b: &Builder, e: &mut Engine, rows: &Rel) -> Step {
        let cover = &self.plan.cover;
        let pkt = rows.terms()[3];

        for j in 0..COUNT {
            let test = cover.waives(cover.offset(pkt, j), j, self.label(j));
            e.branch(test, |e| match j {
                LEFT | RIGHT => self.signature(e, rows, j),
                EARLY | LATE => self.leg(ctx, b, e, rows, j),
                DATE => self.date(e, rows),
                ADJ => self.exception(b, e, rows),
                _ => unreachable!(),
            })?;
        }

        cover.covered(e.proof(), self.edge, pkt);
        Ok(())
    }

    /// Slide over one page's block range on each row. Input columns
    /// always start page, packet waiver offset. Append block and bitmap.
    fn blocks(&self, e: &mut Engine, r: &Rel, j: usize) -> Step<Rel> {
        let b = block(self.label(j));
        e.proof().le_zero_left(b);
        let all = e.range(b, 1 << b.w())?;
        let joined =
            e.bandjoin(r, &all, Tm::zero(b.w()), self.block_top(r.pos(0), j), all.pos(0))?;
        let mut cols = joined.cols();
        cols.push(self.plan.cover.bitmap(cols[1], j, *cols.last().unwrap()));
        Ok(joined.map(&cols))
    }

    /// For signatures/rays, remove allowances from the bitmap,
    /// retaining only nonzero results.
    fn residual(&self, e: &mut Engine, rows: &Rel, j: usize, extra: &[Tm]) -> Step<Rel> {
        let row = self.row(rows);
        let allow = row.allow(self.c, j);
        let mut cols =
            vec![row.page(self.c), self.plan.cover.offset(rows.pos(3), j), allow.ptr, allow.flip];
        cols.extend_from_slice(extra);
        let n = cols.len();
        let mut r = rows.map(&cols);
        if extra.is_empty() {
            r = e.dedup(&r)?;
        }
        let r = self.blocks(e, &r, j)?;

        let mut cols = r.cols();
        let allow = Allow { ptr: cols[2], flip: cols[3] };
        let w = allow.word(self.c, cols[n]);

        // The allowance's bit is false (symbolic step).
        // Waiver bit, hence residual bit, is true.
        let p = e.proof();
        let i = self.column(j);
        p.mask_not(r.at(w), i);
        p.mask_and(r.at(cols[n + 1]), r.at(w.not()), i);
        cols[n + 1] = cols[n + 1].and(w.not());
        assert!(p.knows(bit(r.at(cols[n + 1]), i)));

        nonzero(e, &r.map(&cols), i)
    }

    fn signature(&self, e: &mut Engine, rows: &Rel, j: usize) -> Step {
        self.residual(e, rows, j, &[])?;
        panic!("unexpected residual signature waiver");
    }

    fn leg(&self, ctx: &Context, b: &Builder, e: &mut Engine, rows: &Rel, j: usize) -> Step {
        let side = j - EARLY;
        let c = self.c;
        let cover = &self.plan.cover;
        let row = self.row(rows);
        let allow = row.allow(c, j);
        let r = rows.map(&[
            row.page(c),
            cover.offset(rows.pos(3), j),
            allow.ptr,
            allow.flip,
            row.ix,
            row.mode.gaps[side],
            row.mode.slots[side],
        ]);
        let cur = self.cur.row;
        let terms = r.terms();
        let r = e.rel(
            r.frame().clone(),
            vec![
                terms[0],
                terms[1],
                terms[2],
                terms[3],
                cur.ix,
                cur.mode.gaps[side],
                cur.mode.slots[side],
            ],
        )?;

        // At the cursor the waiver's bit is set and the allowance
        // bit is absent.
        let label = self.label(j);
        let i = self.column(j);
        let a = cur.allow(c, j).word(c, block(label));
        let w = cover.bitmap(r.terms()[1], j, block(label));
        e.proof().mask_not(a, i);
        e.proof().mask_and(w, a.not(), i);

        let h = neg::Layout {
            label,
            last: &|p| self.block_top(p, j),
            decode: &|p, l| self.ray(j, p, l),
            encode: &|p, y| self.label_for(j, p, y),
            word: &|w, ptr, flip, b| {
                cover.bitmap(w, j, b).and(Allow { ptr, flip }.word(c, b).not())
            },
        };
        neg::prove(ctx, e, b, j == LATE, h, &r)
    }

    /// Expand set bits for date or exceptional waivers.
    /// Return columns page, label, extra.
    fn expanded(&self, e: &mut Engine, rows: &Rel, j: usize, extra: Tm) -> Step<Rel> {
        let page = self.row(rows).page(self.c);
        let ptr = self.plan.cover.offset(rows.pos(3), j);
        let mut r = rows.map(&[page, ptr, extra]);
        if j == DATE {
            r = e.dedup(&r)?;
        }
        let r = self.blocks(e, &r, j)?;

        let i = self.column(j);
        let r = nonzero(e, &r, i)?;
        let r = e.expand_mask(&r, r.terms()[4], i)?;
        let label = r.pos(3).app(r.pos(5));
        e.proof().split(self.label(j), BITS);
        Ok(r.map(&[r.pos(0), label, r.pos(2)]))
    }

    fn date(&self, e: &mut Engine, rows: &Rel) -> Step {
        let now = self.c.now(self.row(rows).ix);
        let r = self.expanded(e, rows, DATE, now)?;
        let d = self.plan.dates.get(r.pos(0), r.pos(1));
        e.assert_pos(&r, r.pos(2).ult(d).not());
        Ok(())
    }

    fn exception(&self, b: &Builder, e: &mut Engine, rows: &Rel) -> Step {
        let r = self.expanded(e, rows, ADJ, self.row(rows).ix)?;
        let yz = self.plan.exceptions.get(r.pos(0), r.pos(1));
        let label = r.pos(1);
        e.assert_pos(&r, label.eqb(Tm::zero(label.w())).not());

        let core = r.map(&[r.pos(2), yz.resize(RAY), yz.extract(RAY, RAY)]);
        let rel =
            e.rel(core.frame().clone(), vec![self.cur.row.ix, self.cur.rays[0], self.cur.rays[1]])?;

        // Adjacent-pair blockers are among the dynamic citations.
        e.forget_branch();
        e.focus(&[b.claim().guard]);
        e.tighten_dynamic(&rel)?;
        Ok(())
    }
}

/// Last column mask; bit at i known.
fn nonzero(e: &mut Engine, r: &Rel, i: Tm) -> Step<Rel> {
    let m = r.pos(r.terms().len() - 1);
    let zero = m.eqb(Tm::zero(m.w()));
    let p = e.proof();
    p.mask_zero(m.w(), i);
    p.disprove::<()>(r.at(zero), |_| Ok(())).unwrap();
    e.retain(r, &[zero.not()])
}
