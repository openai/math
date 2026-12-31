//! Reuse the preceding round's caches until the closure stabilizes.
//!
//! Invariant for each Cache component across calls:
//! - Same epoch. Within epoch no node splits.
//! - Monotone lane domains per global ids; ray lists may compact,
//!   Half ports disappear; unjoined may become joined.
//! - VVerts may retire; node tables shrink. Root caches too.
//! - No further assumptions about intervening operations (except
//!   normal solver invariants). E.g. hearing may or may not be up to
//!   date? SATURATE caller must satisfy normal Play preconditions,
//!   and subpasses call tidy as usual.
//!
//! A saturation reset preserves the current relations.

use super::*;
use std::time::{Duration, Instant};

mod arc_consistency;
mod node;
mod q;

#[derive(Default)]
pub(super) struct Cache {
    epoch: I,
    q: q::Cache,
    node: node::Cache,
    ac: arc_consistency::Cache,
}

/// Cheap approximation to fixed point: count support. Ignores
/// marks/wants/symmetries which might trigger further losses.
fn size(s: &Solver) -> I {
    fn d(a: &Dyads) -> I {
        a.mat.iter().map(|x| x.count_ones() as I).sum()
    }
    let mut n = s.net.sq.len() + s.roots.iter().map(d).sum::<I>();
    for v in &s.net.nodes.vs {
        if v.live() {
            n += 1 + d(&v.a);
        }
    }
    for l in &s.net.ls {
        n += l.rays.len();
        for (_, row) in l.half.iter().flatten() {
            n += 1 + row.count();
        }
        if let Some(j) = &l.join {
            for (_, row) in &j.rows {
                n += 1 + row.count();
            }
        }
    }
    n
}
impl Solver {
    pub(super) fn saturate(&mut self, c: &mut Cache, max: I) {
        let epoch = self.net.nodes.epoch;
        if epoch != c.epoch {
            *c = Cache { epoch, ..Cache::default() };
        }
        let total = Instant::now();
        let (mut p, mut q, mut a) = (Duration::ZERO, Duration::ZERO, Duration::ZERO);
        let mut n = size(self);
        if max == 0 {
            return;
        }
        let mut reach = c.ac.reach(self);
        let mut k = 0;
        while k < max {
            let mut t = Instant::now();
            node::step(self, &mut c.node);
            p += t.elapsed();
            t = Instant::now();
            q::step(self, &mut c.q);
            q += t.elapsed();
            t = Instant::now();
            arc_consistency::step(self, &mut c.ac, &mut reach);
            a += t.elapsed();
            k += 1;
            let m = size(self);
            if m >= n {
                break;
            }
            n = m;
        }
        println!(
            "sat {k} {:.3} p{:.3} q{:.3} a{:.3}",
            total.elapsed().as_secs_f64(),
            p.as_secs_f64(),
            q.as_secs_f64(),
            a.as_secs_f64()
        );
    }
}
