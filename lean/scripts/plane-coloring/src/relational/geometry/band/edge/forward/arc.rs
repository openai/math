//! Cheap row arc-consistency pass.
//!
//! For each proposed symbol y, ensure witnesses x meeting
//! * each pin gap (ask equal phase when both interior)
//! * each marker, distinct angle from y if twice compulsory
//! * both exits: interpolate to the next or previous pinned phase.
//!   Take x at the pinned phase if the tone-pair carried out of
//!   y survives up to it; else take x at the first change.
//!
//! As well as being in the row, x and y have to be compatible at
//! both endpoints, by the current dyad tables.

use super::*;
use rows::{Input, jobs};

pub(super) fn quiet(sp: Spine, x: Ray) -> [I; 2] {
    let l = catalog().quiet[sp[0].t][x.q[0]];
    let r = catalog().quiet[sp[1].t][x.q[1]];
    from_fn(|i| (l[i] as I % 16) * 16 + r[i] as I % 16)
}

fn packet(
    job: &Input,
    anchors: &[I],
    query: &[I],
    no: &mut Vec<(I, Need)>,
    root: Option<&[Block]>,
) {
    let sp = book().sp[job.k.sp];
    let masks = job.masks(query, anchors);

    // Bucket columns by pin gap. Initialize obligations; no gap
    // obligation in same bucket; non-twice marks met at anchor itself.
    let mut all = Set::ZERO;
    let mut end = Set::ZERO;
    let mut by_gap = [Set::ZERO; 12];
    let mut by_tone = vec![[Set::ZERO; 2]; 256];
    let mut marked = vec![Set::ZERO; job.need.len()];
    for (j, &i) in anchors.iter().enumerate() {
        let y = job.ray[i];
        all.add(j);
        by_gap[y.d].add(j);
        if y.end() {
            end.add(j);
        }
        let [b, a] = quiet(sp, y);
        by_tone[b][0].add(j);
        by_tone[a][1].add(j);
        for m in bits(job.hit[i] & !job.twice & job.all()) {
            marked[m].add(j);
        }
    }
    let odd = all ^ end;
    let mut gaps = by_gap;
    let mut left = Set::ZERO;
    let mut right = Set::ZERO;
    for (i, &u) in query.iter().enumerate() {
        let x = job.ray[u];
        let d = x.d;
        let [mut pre, mut eq_all, mut post] = masks.ask(i, x.slot());
        if let Some(r) = root {
            pre = pre & r[u][POST];
            eq_all = eq_all & r[u][EQ];
            post = post & r[u][PRE];
        }
        let eq = eq_all & (Set::ONE ^ by_gap[d]);
        let (bucket, any, before, after) = if x.end() {
            let z = (eq & end) | (pre & odd);
            let a = z & (by_gap[(d + 11) % 12] | by_gap[(d + 10) % 12]);
            let b = z & (by_gap[(d + 1) % 12] | by_gap[(d + 2) % 12]);
            (z, z, b, a)
        } else {
            let z = (eq & odd) | (post & end);
            let w = z | post | (pre & odd);
            let a = (pre & by_gap[d]) | (post & by_gap[d - 1]);
            let b = post & (by_gap[d] | by_gap[(d + 1) % 12]);
            (z, w, b, a)
        };
        gaps[d] = gaps[d] | bucket;
        for m in bits(job.hit[u] & job.all()) {
            marked[m] = marked[m] | any;
        }

        let [l, r] = quiet(sp, x);
        if x.end() || l != r {
            left = left | (before & by_tone[r][0]);
            right = right | (after & by_tone[l][1]);
        }
    }

    let mut check = |witnesses: Set, need| {
        let bad = all & (Set::ONE ^ witnesses);
        for j in bad.iter() {
            no.push((anchors[j], need));
        }
        all = all ^ bad;
    };
    check(left, 12);
    check(right, 13);
    for (i, w) in gaps.into_iter().enumerate() {
        check(w, small(i));
    }
    for (&m, w) in job.need.iter().zip(marked) {
        check(w, m);
    }
}

impl Solver {
    /// `a[:lanes[:layers]]`
    pub(super) fn arc(&mut self, args: &[&str]) {
        let s = self.clock.tick();
        let mode = |i| args.get(i).copied().unwrap_or("");
        let spot = mode(0).strip_prefix('*');
        let mut js = jobs(&mut self.net.ls, if spot.is_some() { "" } else { mode(0) }, mode(1));
        if let Some(spec) = spot {
            super::angular::spot(&mut js, &self.net.nodes.vs, spec.parse().unwrap_or(1));
        }
        let edits = par(
            &mut js,
            || (),
            |_, _, w| {
                let inp = w.input(&self.net.nodes.vs, &self.roots);
                let ids: Vec<_> = (0..inp.ix.len()).collect();
                let mut no = vec![];
                let rr = w.rel.map(|r| r.restrict(&inp.ix));
                for (j, anchors) in ids.chunks(B).enumerate() {
                    packet(
                        &inp,
                        anchors,
                        &ids,
                        &mut no,
                        rr.as_ref().map(|r| r.batch[j].as_slice()),
                    );
                }
                no.into_iter()
                    .map(|(x, m)| {
                        w.row.del(inp.ix[x]);
                        (small(w.ids[inp.ix[x]]), m)
                    })
                    .collect::<Vec<_>>()
            },
        );
        for (w, no) in js.into_iter().zip(edits) {
            if !no.is_empty() {
                self.log.tape[w.k.sp].arc.push((w.k.pack(), small(s), no));
            }
        }
        self.tidy();
    }
}
