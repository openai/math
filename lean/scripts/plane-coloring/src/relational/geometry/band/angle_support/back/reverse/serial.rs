//! Serial-column reachability demands.

use super::*;
mod flow_cut;

const NIL: usize = usize::MAX;

impl Desk<'_, '_> {
    pub(super) fn serial(&mut self, stage: &Stage, deletes: Deletes) {
        let l = self.l;
        let mut roots: BTreeMap<Col, Vec<(X, Gap)>> = BTreeMap::new();
        for y in deletes.sym {
            roots.entry(None).or_default().push((y, l.geo.pin(l.z[y])));
        }
        for Pair(x, d, y) in deletes.pair {
            roots.entry(Some(x)).or_default().push((y, d));
        }

        self.flow_cut(stage, roots)
    }
}
