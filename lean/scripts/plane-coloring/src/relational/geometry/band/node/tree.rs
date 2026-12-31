//! Hints for the local tree checks.
use super::*;
use crate::relational_algebra::{Bv, Column, Table, Tm};

pub(super) fn fill(f: &NodeData, args: &mut crate::relational_rules::Args) {
    let es = &f.entries;
    let mut inv = vec![0; es.len()];
    for (i, e) in es.iter().enumerate() {
        inv[e.tin] = i;
    }
    let inv = Column::from_fn(24, es.len(), |i| Bv::new(24, inv[i]));
    args.tables.insert("treeInv".into(), Table::lit(inv));

    let mut ids = BTreeMap::new();
    let rep = Column::from_fn(24, es.len(), |i| {
        let e = &es[i];
        let key = (e.t, e.grp, e.mask.0);
        Bv::new(24, if e.yes { *ids.entry(key).or_insert(i) } else { 0 })
    });
    args.tables.insert("treeRep".into(), Table::lit(rep));

    let k = args.tables["treeGroups"].n();
    let m = args.tables["treeMasks"].n();
    assert!(k < 1 << 21 && m < 1 << 34);
    args.scalars.insert("treeKSize".into(), Tm::nat(21, k));
    args.scalars.insert("treeMSize".into(), Tm::nat(34, m));
}
