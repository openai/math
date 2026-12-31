//! Replay trace. Put a ticket on the target shot, then refute this
//! using mask resolutions. A failed AC step now becomes another clause:
//! inhibit even a shot agreeing with the anchor only on the fields
//! used here, in any matching context.

use super::*;

fn step(v: &View, s: &mut Solver, pool: &mut Pool, warm: &mut Warm, b: &Base, step: &trace::Step) {
    let x = &v.g.w.xs[step.x];
    let base = v.base(b);
    let mut anchor = BLANK;
    anchor.a[Z] = x.z;
    anchor.a[Q..Q + 4].copy_from_slice(&v.qs[step.x]);
    if s.blocked(base.and(anchor)) {
        return;
    }

    match step.why {
        arc_consistency::Loss::Need(n) => {
            let mut k = base;
            k.t = pool.need(s, v, b, n);
            k.a[X..].copy_from_slice(&anchor.a[..5]);
            let gap = if let Need::Cell(y) = n {
                k.a[D] = arc_consistency::cell_gap(zone(x.z as I), zone(y)) as u8;
                k.a[D]
            } else {
                0
            };
            let proof = s.refute(k, true, |s, z| warm.at(s, v, b, step.x, z));
            let used = s.cube(proof);
            let mut out = BLANK;
            out.a[Z] = x.z;
            out.a[Q..Q + 4].copy_from_slice(&used.a[X + 1..]);
            out.p = used.p;
            if let Need::Mark(u, _) = n {
                out.p[u] = base.p[u];
            }
            s.leaf(Clause::plain(out), Leaf::Need { ticket: k.t, gap, proof });
        }
        arc_consistency::Loss::Exit(side, key) => {
            let first = pool.exit(s, v, x, side, key);
            let mut out = anchor;
            let proof = from_fn(|case| {
                let k = Cube { t: first + case as u32, ..base };
                let i = s.refute(k, false, |_, _| {});
                out = out.and(Cube { p: s.cube(i).p, ..BLANK });
                i
            });
            s.leaf(Clause::plain(out), Leaf::Exit(Box::new(Escape { first, proof })));
        }
    }
}

pub fn solve(
    v: &View,
    s: &mut Solver,
    pool: &mut Pool,
    trace: &Trace,
    goals: &[(Query, I)],
    answers: &mut Vec<Answer>,
) {
    let mut warm = Warm::new(trace);
    for (b, r) in &trace.bases {
        for e in r.steps.iter().rev() {
            step(v, s, pool, &mut warm, b, e);
        }
    }

    for group in goals.chunk_by(|a, b| a.0.base == b.0.base) {
        let b = &group[0].0.base;
        let mut k = v.base(b);
        if let Some(n) = trace.bases[b].has {
            k.t = pool.need(s, v, b, n);
            let proof = s.refute(k, false, |_, _| {});
            for &(_, row) in group {
                answers.push(Answer { row, ticket: k.t, proof });
            }
        } else {
            for &(q, row) in group {
                k.t = pool.window(s, v, q.vote.unwrap());
                let proof = s.refute(k, false, |_, _| {});
                answers.push(Answer { row, ticket: k.t, proof });
            }
        }
    }
}
