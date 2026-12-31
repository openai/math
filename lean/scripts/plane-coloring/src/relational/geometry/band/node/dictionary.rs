//! Serialization of Tree as Band schema parameters.
use super::*;
use crate::relational_algebra::{Bv, Column, Tm};

pub(super) fn fill(f: &NodeData, args: &mut crate::relational_rules::Args) {
    let es = &f.entries;
    let mut masks = vec![];
    // IDs <14 earmarked for complementary pairs.
    let mut ids = BTreeMap::new();
    for t in 0..2 {
        for k in 0..icons(t) {
            let m: Mask = (0..ty(t).p.len()).filter(|&p| pay(t, pipe(t, p), k)).collect();
            assert!(ids.insert((t, m.0), masks.len()).is_none());
            masks.push((t, m));
        }
    }

    let mut groups = vec![];
    let info = Column::from_fn(14 + 8 * 24, es.len(), |i| {
        let e = &es[i];
        let mask = *ids.entry((e.t, e.mask.0)).or_insert_with(|| {
            let n = masks.len();
            masks.push((e.t, e.mask));
            n
        });
        if e.grp == groups.len() {
            groups.push(e);
        }
        let first = e.children.map_or(i, |[l, r]| {
            assert_eq!(l + 1, r);
            l
        });
        Bv::pack(&[
            Bv::new(2, e.t),
            Bv::new(10, e.grp),
            Bv::new(24, e.tin),
            Bv::new(24, e.last),
            Bv::new(24, first),
            Bv::new(24, e.parent.unwrap_or(i)),
            Bv::new(24, e.birth),
            Bv::new(24, es[first].birth),
            Bv::new(1, e.yes as I),
            Bv::new(1, e.twice as I),
            Bv::new(24, mask),
            Bv::new(24, e.keep),
        ])
    });
    args.scalars.insert("treeSize".into(), Tm::nat(24, es.len()));
    let mut add = |name: &str, data: Column| {
        args.tables.insert(name.into(), crate::relational_algebra::Table::lit(data));
    };
    add("treeInfo", info);
    add(
        "treeGroups",
        Column::from_fn(1, groups.len() * 2048, |i| {
            let k = groups[i / 2048].sym.contains(&G(i % 2048));
            Bv::new(1, k as I)
        }),
    );
    add("normTags", Column::from_fn(3, groups.len(), |i| Bv::new(3, 1 + 2 * groups[i].t)));
    let cos: Vec<_> = groups.iter().map(|e| Coset::new(e.t, &e.sym)).collect();
    add(
        "normTable",
        Column::from_fn(11, cos.len() * 2048, |i| {
            let g = i % 2048;
            Bv::new(11, if g < 1440 { cos[i / 2048].norm(G(g)).0 } else { 0 })
        }),
    );
    add("treeRoots", Column::from_fn(24, 4, |i| Bv::new(24, i)));
    add(
        "treeMasks",
        Column::from_fn(1, masks.len() * 1024, |i| {
            let (t, m) = &masks[i / 1024];
            let p = i % 1024;
            Bv::new(1, (p < ty(*t).p.len() && m.get(p)) as I)
        }),
    );
}
