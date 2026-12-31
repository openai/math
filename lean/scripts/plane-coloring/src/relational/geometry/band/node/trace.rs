//! Intermediate proof logs, private solver format. A bulk row loc
//! encodes the fields after Context in an N key.

use super::*;

// Every entry means: ban on one atom, with proof reason + move.
// For Sym key p the loc uses a Pair-shaped slot (d=0, q=p), as it
// shares reasoning. Positive gaps always denote Pair losses.
pub(super) fn loc(p: I, d: I, q: I) -> u32 {
    (p | (d << 10) | (q << 14)) as u32
}

// Reasons and their payloads, low bits first:
pub(super) const TURN: u32 = 0; // pair;     g11
pub(super) const NO: u32 = 1; // pair;     ancestor ctx24, g11
pub(super) const HUSH: u32 = 2; // pair;     side1(positive), both1
pub(super) const FULL: u32 = 3; // pair;     marker24, trigger24
pub(super) const FIND: u32 = 4; // pair;     marker24
pub(super) const EMPTY: u32 = 5; // Has;      marker24 or root if general
pub(super) const SWEEP: u32 = 6; // pair;     job32
pub(super) const DEAD: u32 = 7; // Has;      job32
pub(super) const NOTE: u32 = 8; // Beat;     job32

pub(super) const SPARK: u32 = 9; // Has;      blockers24 aisle13
pub(super) const LEX: u32 = 10; // pair;      negative query24 g11
pub(super) const LEX_YES: u32 = 11; // auxiliary: payload yes-query24 g11, row cover24

// Auxiliary atom ban Deficit(ctx, yes-ancestor m24, g11), payload
// separate.
pub(super) struct Credit {
    pub ctx: u32,
    pub stamp: u32,
    pub m: u32,
    pub g: u32,
    pub cover: u32,
}

pub(super) struct Batch {
    pub ctx: u32,
    pub stamp: u32,
    pub why: u32,
    pub n: u32,
    pub payload: u64,
}

#[derive(Default)]
pub(super) struct Trace {
    pub rows: Vec<u32>,
    pub batches: Vec<Batch>,
    pub credits: Vec<Credit>,
    pub jobs: Vec<Sweep>,
    pub pre: Vec<Domain>,
}

pub(super) struct Sweep {
    pub ctx: u32,
    pub stamp: u32,
    pub marks: Vec<u32>,
    pub dom: Mask,
    pub pairs: Vec<u16>,
    pub tunes: Vec<u32>,
}

pub(super) struct Domain {
    pub ctx: u32,
    pub stamp: u32,
    pub dom: Mask,
}

dump_impl!(Trace, rows, batches, credits, jobs, pre);
dump_impl!(Credit, ctx, stamp, m, g, cover);
dump_impl!(Batch, ctx, stamp, why, n, payload);
dump_impl!(Sweep, ctx, stamp, marks, dom, pairs, tunes);
dump_impl!(Domain, ctx, stamp, dom);

impl Trace {
    fn batch(&mut self, ctx: I, stamp: Stamp, why: u32, payload: u64, rows: &[u32]) {
        if !rows.is_empty() {
            self.rows.extend_from_slice(rows);
            self.batches.push(Batch {
                ctx: small(ctx),
                stamp: small(stamp),
                why,
                payload,
                n: small(rows.len()),
            });
        }
    }

    pub(super) fn before_split(&mut self, v: &VVert, stamp: Stamp) {
        self.pre.push(Domain { ctx: small(v.ctx), stamp: small(stamp), dom: v.dom() });
    }
}

pub(super) struct Local {
    pub clock: Clock,
    ctx: I,
    trace: Trace,
}

impl Local {
    pub fn new(clock: Clock, ctx: I) -> Self {
        Local { clock, ctx, trace: Trace::default() }
    }

    pub fn batch(&mut self, stamp: Stamp, why: u32, payload: u64, rows: &[u32]) {
        self.trace.batch(self.ctx, stamp, why, payload, rows)
    }

    pub fn credit(&mut self, stamp: Stamp, m: I, g: G, cover: I) {
        self.trace.credits.push(Credit {
            ctx: small(self.ctx),
            stamp: small(stamp),
            m: small(m),
            g: small(g.0),
            cover: small(cover),
        });
    }

    pub fn empty(&mut self, marker: I) {
        let stamp = self.clock.tick();
        self.batch(stamp, EMPTY, marker as u64, &[0]);
    }

    /// Angular outputs, preserving replay capsule iff needed.
    pub fn sweep(&mut self, v: &VVert, stamp: Stamp, dead: bool, pairs: &[u32], notes: &[u32]) {
        if !dead && pairs.is_empty() && notes.is_empty() {
            return;
        }
        let job = self.trace.jobs.len() as u64;
        if dead {
            self.batch(stamp, DEAD, job, &[0]);
        } else {
            self.batch(stamp, SWEEP, job, pairs);
            self.batch(stamp, NOTE, job, notes);
        }
        // Lower triangle packed
        let n = v.a.ps.len();
        let mut cells = Vec::with_capacity(n * (n + 1) / 2);
        for i in 0..n {
            let from = (i + 1) * (n + 1) + 1;
            cells.extend_from_slice(&v.a.mat[from..from + i + 1]);
        }
        self.trace.jobs.push(Sweep {
            ctx: small(self.ctx),
            stamp: small(stamp),
            marks: v.marks.iter().copied().map(small).collect(),
            dom: v.dom(),
            pairs: cells,
            tunes: v.tunes.clone(),
        });
    }

    pub fn join(self, clock: &mut Clock, t: &mut Trace) {
        clock.merge(self.clock);
        let Trace { rows, batches, credits, jobs, pre } = self.trace;
        assert!(pre.is_empty());
        let add = t.jobs.len() as u64;
        t.rows.extend(rows);
        t.credits.extend(credits);
        t.jobs.extend(jobs);
        for mut b in batches {
            if matches!(b.why, SWEEP | DEAD | NOTE) {
                b.payload += add;
            }
            t.batches.push(b);
        }
    }
}
