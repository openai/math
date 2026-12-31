pub(super) use super::super::node::Cache;
use super::*;

pub(super) fn step(s: &mut Solver, c: &mut Cache) {
    s.play_cached(c);
    s.net.nodes.cheap(catalog(), &mut s.clock);
    s.hear_cached(c);
    s.root_play_cached(c);
}
