//! Common keys and ranks for tube proof modules.
//!
//! Stamps used by Tube:
//! * after Square open through open+64: raw,
//! * after that through pre-64: inner,
//! * after that through pre: outer,
//! * after Square vote through post: outer (hearing); reserved post-200..=post.
//!
//! A site has a dense id, sequential in phase/jobs order. This fits
//! payload `JOB` bits. Distinct sites have distinct (open stamp,square id).

use super::*;
use crate::relational_algebra::{Bv, Column, Table, Tm};

// Codec widths
pub const JOB: I = 24;
pub const SQ: I = 18;
pub const EPOCH: I = 24;
pub const PORT: I = 35;
pub const SCENE: I = SQ + 4 * PORT;
pub const ZONE: I = 8;
pub const PIPE: I = 12;
pub const SHOT: I = ZONE + 4 * PIPE;
pub const BAR: I = 20;
pub const RAY: I = 18;

pub fn port(p: Port) -> I {
    square::solve::encode(p) as I
}

pub fn zone_code(s: &Square, z: Zone) -> I {
    s.axis(0, 0).gap(z) | s.axis(0, 1).gap(z) << 4
}
pub fn q(t: I, p: I) -> I {
    t * 1024 + p
}

#[derive(Clone, Copy)]
pub struct Site<'a> {
    pub phase: &'a Phase,
    pub job: &'a Job,
    pub id: I,
}

impl<'a> Site<'a> {
    pub fn grid(self) -> Grid<'a> {
        Grid::new(&self.phase.snap, &self.job.data)
    }
}

impl TubeData {
    pub fn jobs(&self) -> Vec<Site<'_>> {
        let mut out = vec![];
        for phase in &self.phases {
            for job in &phase.jobs {
                out.push(Site { phase, job, id: out.len() });
            }
        }
        assert!(crate::relational_algebra::bits(out.len()) <= JOB);
        out
    }
}

#[derive(Clone, Copy)]
pub struct Keys {
    /// Site id lookup tables
    pub sq: Table,

    pub open: Table,
    pub pre: Table,
}

impl Keys {
    pub fn new(f: &TubeData) -> Self {
        let jobs = f.jobs();
        let make = |w: I, f: fn(Site) -> I| {
            Table::lit(Column::from_fn(w, jobs.len(), |i| {
                let x = f(jobs[i]);
                assert!(crate::relational_algebra::bits(x) <= w);
                Bv::new(w, x)
            }))
        };
        Self {
            sq: make(SQ, |t| t.job.data.sq),

            open: make(RANK_W, |t| t.phase.snap.open),
            pre: make(RANK_W, |t| t.phase.pre),
        }
    }

    pub fn n(self) -> I {
        self.sq.n()
    }
    pub fn valid(self, site: Tm) -> Tm {
        assert!(crate::relational_algebra::bits(self.n()) <= site.w());
        site.ult(Tm::nat(site.w(), self.n()))
    }
}
