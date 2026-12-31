//! Query script.

use super::*;
use crate::joins::Test;
use rel::*;

impl Problem {
    pub(super) fn prove(&self, e: &mut Engine) -> Step {
        let losses = e.range(self.loss_ix, self.n)?;
        self.begin(e, &losses)?;
        let (pairs, expiry) = self.initial(e, &losses)?;
        let lists = self.statics(e, pairs, expiry)?;
        self.dynamics(e, lists, expiry)
    }

    /// Start at the Loss table. Enables all requests, and learn facts
    /// about masks from `fits`. Also align packed terms from our scalar
    /// definitions with those in hypotheses.
    fn begin(&self, e: &mut Engine, losses: &Rel) -> Step {
        let mode_bound = self.input.mode.below(6);
        let start = self.input.enabled.and(mode_bound);
        let col = losses.frame().expr(e.proof(), pos(losses, start));
        e.proof().check_at(losses.n(), losses.frame().i(), &[], col);

        // A small enumeration (16 bits) to derive membership in
        // the initial shape mask.
        let coords = self.shape.dims.into_iter().chain([self.delta]).collect::<Vec<_>>();

        let goals = [
            self.hit,
            self.key.eqb(self.value),
            self.ok,
            self.shape.fits,
            self.sp.eqb(self.y_sp),
            self.y.below(rays().len()),
            self.delta.below(12),
        ];
        let masks = [live(self.leader.mask), live(self.follower.mask), self.has_final];
        let mut roots = e.proof().hyps().to_vec();
        roots.extend(goals);
        roots.extend(masks);
        roots.push(start);
        roots.push(self.shape.has);
        for b in self.blockers() {
            for i in b.rules.clone() {
                roots.push(e.query().cfg.dynamic[&i].inputs[0].eqb(b.key));
            }
        }
        crate::joins::saturate(e.proof(), &roots);

        for t in goals {
            assert!(e.proof().knows(t));
        }

        let mut shape = e.unit()?;
        for c in coords {
            let scan = e.range(c, 1 << c.w())?;
            shape = join(e, &shape, &scan, Tm::zero(0))?;
        }
        let implication = self.shape.fits.and(self.delta.below(12)).not().or(self.shape.has);
        e.assert_pos(&shape, pos(&shape, implication));
        assert!(e.proof().knows(self.shape.has));
        crate::joins::saturate(e.proof(), &roots);

        for t in masks {
            assert!(e.proof().knows(t));
        }
        for b in self.blockers() {
            for i in b.rules.clone() {
                let key = e.query().cfg.dynamic[&i].inputs[0];
                assert!(e.proof().equal(key, b.key));
            }
        }

        e.alive()
    }

    fn blockers(&self) -> [&Blocker; 11] {
        let (a, b) = (&self.leader, &self.follower);
        [
            &self.root,
            &self.root_pair,
            &self.full,
            &a.node,
            &a.pivot,
            &a.dyad,
            &a.half,
            &b.node,
            &b.pivot,
            &b.dyad,
            &b.half,
        ]
    }

    fn time(&self) -> Tm {
        // One extra bit for the sentinel "never expired".
        self.rank.resize(self.rank.w() + 1)
    }

    fn initial(&self, e: &mut Engine, losses: &Rel) -> Step<(Stage, Tm)> {
        let a = &self.leader;
        let mode = self.input.mode;
        let req = project(e, losses, &[self.input.query, a.side, mode, self.sp])?;
        let lo = req.bound(e, self.time(), false)?;

        // y's expiry (first stamp at which blocked by root memo).
        let rays = e.range(self.y, rays().len())?;
        let (expiry, rays) = e.score_tests(&rays, self.rank, &tests(&rays, None, &[&self.root]))?;
        e.proof().le_lt_trans(lo, self.time(), expiry);
        let atlas = {
            let modes = e.range(mode, 6)?;
            let r = join(e, &modes, &rays, Tm::zero(0))?;
            keep(e, &r, self.ok)?
        };

        let keys = {
            let pools = project(e, &req.dest, &[self.pool])?;
            let cand = e.range(self.i, 1 << self.i.w())?;
            let hits = join(e, &pools.dest, &cand, Tm::zero(0))?;
            let hits = keep(e, &hits, self.hit)?;
            join(e, &pools.domain, &hits, pools.id)?
        };
        let rows = e.rangejoin(
            &keys,
            &atlas,
            pos(&keys, Tm::pack(&[self.key, self.sp, mode])),
            pos(&atlas, Tm::pack(&[self.value, self.y_sp, mode])),
            pos(&keys, lo),
            pos(&atlas, expiry),
        )?;
        Ok((Stage { losses: req.domain, rows, tag: req.id }, expiry))
    }

    fn statics(&self, e: &mut Engine, pairs: Stage, expiry: Tm) -> Step<Stage> {
        let a = &self.leader;
        let b = &self.follower;

        // Group pairs agreeing on the leader ray signature, making
        // a list of y's in each group. Also compute latest expiry.
        let group = project(e, &pairs.rows, &[a.v, self.zy, pairs.tag])?;
        let sy = split(e, group.dest.n(), group.id, &group.domain, &[self.y, b.v])?;
        let latest = group.bound(e, expiry, true)?;
        e.proof().lt_le_trans(self.time(), expiry, latest);

        // Factors through the leader context and stamp: for each
        // group, apply the node and pivot blockers.
        let stage = {
            let t = project(e, &pairs.losses, &[a.side, self.sp, a.port, self.rank, pairs.tag])?;
            let rows = e.rangejoin(
                &t.dest,
                &group.dest,
                pos(&t.dest, pairs.tag),
                pos(&group.dest, pairs.tag),
                pos(&t.dest, self.time()),
                pos(&group.dest, latest),
            )?;
            let rows =
                e.retain_dynamic(&rows, &tests(&rows, Some(self.rank), &[&a.node, &a.pivot]))?;
            complete(e, t, &rows, &[a.v, self.zy, sy.tag])?
        };

        // Compute masks (compatible shape and leader static
        // compatibility), still grouped.
        let mut stage = {
            let (t, rows) = stage.join(e, &[a.u, self.zx, self.input.mode, self.input.twice])?;
            let rows = keep(e, &rows, live(a.mask))?;
            complete(e, t, &rows, &[sy.tag, a.mask])?
        };

        // Now considering individual y's, intersect with the follower
        // static test as well.
        stage.rows = join(e, &stage.rows, &sy.rows, sy.tag)?;
        let mut stage = {
            let (t, rows) = stage.join(e, &[b.u])?;
            let rows = keep(e, &rows, live(b.mask))?;
            complete(e, t, &rows, &[self.y, b.mask])?
        };

        let deltas = e.range(self.delta, 12)?;
        let masks = e.range(b.mask, 1 << b.mask.w())?;
        let bits = join(e, &masks, &deltas, Tm::zero(0))?;
        let bits = keep(e, &bits, self.has_final)?;
        stage.rows = join(e, &stage.rows, &bits, b.mask)?;

        Ok(stage)
    }

    fn dynamics(&self, e: &mut Engine, mut stage: Stage, expiry: Tm) -> Step {
        // Repeatedly transform lists of (y,delta)'s.
        let a = &self.leader;
        let b = &self.follower;
        let payload = [self.y, self.delta];
        {
            let (t, rows) = stage.join(e, &[a.side, self.sp, a.u, a.port, self.rank])?;
            let mut cuts = vec![Test::Plain(pos(&rows, self.time().ult(expiry)))];
            cuts.extend(tests(&rows, Some(self.rank), &[&a.half, &a.dyad]));
            let rows = e.retain_dynamic(&rows, &cuts)?;
            stage = complete(e, t, &rows, &payload)?;
        }
        {
            let (t, rows) = stage.join(e, &[self.sp, self.input.x, self.rank])?;
            let rows =
                e.retain_dynamic(&rows, &tests(&rows, Some(self.rank), &[&self.root_pair]))?;
            stage = complete(e, t, &rows, &payload)?;
        }
        {
            let (t, rows) = stage.join(e, &[b.side, self.sp, b.u, b.port, self.rank])?;
            let rows = e.retain_dynamic(
                &rows,
                &tests(&rows, Some(self.rank), &[&b.node, &b.pivot, &b.half, &b.dyad]),
            )?;
            // Last blocker doesn't use delta.
            stage = complete(e, t, &rows, &[self.y])?;
        }
        let (_, rows) = stage.join(e, &[self.input.k, self.rank])?;
        e.retain_dynamic(&rows, &tests(&rows, Some(self.rank), &[&self.full]))?;
        panic!("surviving arc responses");
    }
}

fn tests(r: &Rel, rank: Option<Tm>, blocks: &[&Blocker]) -> Vec<Test> {
    let mut out = vec![];
    for b in blocks {
        for i in b.rules.clone() {
            let mut args = vec![pos(r, b.key), Tm::bool(true)];
            if let Some(s) = rank {
                args.push(pos(r, s));
            }
            out.push(Test::Dynamic(i, args));
        }
    }
    out
}

struct Stage {
    losses: Rel,
    rows: Rel,
    tag: Tm,
}

impl Stage {
    /// New list-transform tasks, and their join with the current items.
    fn join(&self, e: &mut Engine, keys: &[Tm]) -> Step<(Image, Rel)> {
        let mut keys = keys.to_vec();
        keys.push(self.tag);
        let img = project(e, &self.losses, &keys)?;
        let rows = join(e, &img.dest, &self.rows, self.tag)?;
        Ok((img, rows))
    }
}

/// Advance a stage: make new lists of the given payloads, and associate
/// with each loss the corresponding list (filtering out empty lists).
fn complete(e: &mut Engine, img: Image, rows: &Rel, payload: &[Tm]) -> Step<Stage> {
    let Lists { tag, rows } = split(e, img.dest.n(), img.id, rows, payload)?;
    let losses = keep(e, &img.domain, live(tag))?;
    Ok(Stage { losses, rows, tag })
}
