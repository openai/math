//! Interpret the charge predicates in the frame atlas.
//!
//! Trace charges across a pivot edge. Choose one orientation per mask and hitting pipe, and a
//! common near end per spine.

use super::*;
use crate::relational_algebra::{Bv, Column, Tm};

fn cover_two(sets: &[u64]) -> (I, I) {
    let Some(&first) = sets.first() else {
        return (0, 0);
    };
    for u in bits(first) {
        let common = sets.iter().copied().filter(|&s| s >> u & 1 == 0).fold(u64::MAX, |a, b| a & b);
        if let Some(v) = bits(common).next() {
            return (u, v);
        }
    }
    panic!("no token cover");
}

pub(super) fn fill(_f: &NodeData, args: &mut crate::relational_rules::Args) {
    let sides: Vec<_> = book()
        .sp
        .iter()
        .map(|x| {
            [0, 1]
                .into_iter()
                .find(|&r| {
                    let Side { t, p, .. } = x[r];
                    t < T && (0..icons(t)).any(|k| pay(t, pipe(t, p), k))
                })
                .unwrap_or(0)
        })
        .collect();
    let rays = source().rays();
    let mut ids = vec![0; 14 * 1024];
    let mut rows = vec![];
    for t in 0..2 {
        for k in 0..icons(t) {
            let mask = [0, 4][t] + k;
            for (p, &a) in ty(t).p.iter().enumerate() {
                if !pay(t, a, k) {
                    continue;
                }

                let r = sides[a.id];
                let x = book().sp[a.id];
                assert_eq!(x[r].t, t);
                let &g = ty(t).sym.iter().find(|g| g.p(t, p) == x[r].p).unwrap();
                let sets: Vec<_> = rays[a.id]
                    .iter()
                    .filter(|y| pay(t, pipe(t, g.inv().p(t, y.q[r])), k ^ 1))
                    .map(|y| pipe(x[r ^ 1].t, y.q[r ^ 1]).spent)
                    .collect();
                let (u, v) = cover_two(&sets);

                ids[mask * 1024 + p] = rows.len();
                rows.push(Bv::pack(&[
                    Bv::new(24, mask),
                    Bv::new(12, t * 1024 + p),
                    Bv::new(11, g.0),
                    Bv::new(7, a.id),
                    Bv::new(6, u),
                    Bv::new(6, v),
                ]));
            }
        }
    }
    args.scalars.insert("chargeN".into(), Tm::nat(10, rows.len()));
    let mut add = |name: &str, data: Column| {
        args.tables.insert(name.into(), crate::relational_algebra::Table::lit(data));
    };
    add("chargeRows", Column::from_fn(66, rows.len(), |i| rows[i].clone()));
    add("chargeIds", Column::from_fn(10, ids.len(), |i| Bv::new(10, ids[i])));
    add("chargeSides", Column::from_fn(1, sides.len(), |i| Bv::new(1, sides[i])));
}
