use super::*;
pub(super) use crate::geometry::band::square::solve::cache::Cache;

pub(super) fn step(s: &mut Solver, c: &mut Cache) {
    c.vote(&mut s.sq, &mut s.net, &mut s.clock);
    s.tidy();
}
