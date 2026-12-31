// Goals for the payoff from a band of knots. Nothing about
// the reported leaves or their biases is trusted independently.

use super::driver::*;
use crate::relational_algebra::{Bv, Column, Table, Tm};
use std::path::Path;

type Row = (usize, bool, usize, usize);

/// Surviving type D leaves. For each: (context, flip, mark4, mark5).
/// If !flip, designate bits AC (mask 5) as wide, else BD (10).
/// Marks should be obligatory and witness hits with outside colors
/// 4 and 5 respectively. Limit 4096 survivors. Deterministic order.
pub(super) fn win(dir: &Path, rows: impl IntoIterator<Item = Row>) {
    rows.into_iter().collect::<Vec<_>>().write_dump(dir.join("pay_win"));
}

pub(super) struct PayoffData(Vec<Row>);

impl BandComponent for PayoffData {
    fn load(dir: &Path) -> Self {
        let path = dir.join("pay_win");
        // Allows using an intermediate solver for tests/demanding
        // other goals even when these final goals aren't established.
        if !path.try_exists().unwrap() {
            return PayoffData(vec![]);
        }
        PayoffData(Vec::read_dump(path))
    }

    fn dictionary(&self, _k: &BandData, args: &mut crate::relational_rules::Args) {
        assert!(self.0.len() <= 4096);
        let mut slots = Vec::new();
        let mut rows = Column::new(1 + 24 + 1 + 24 + 24);
        for (z, &(ctx, flip, a, b)) in self.0.iter().enumerate() {
            if slots.len() <= ctx {
                slots.resize(ctx + 1, 0);
            }
            slots[ctx] = z;
            rows.push(&Bv::pack(&[
                Bv::bool(true),
                Bv::new(24, ctx),
                Bv::bool(flip),
                Bv::new(24, a),
                Bv::new(24, b),
            ]));
        }
        let index = Column::from_fn(12, slots.len(), |i| Bv::new(12, slots[i]));
        args.tables.insert("payRows".into(), Table::lit(rows));
        args.tables.insert("payIndex".into(), Table::lit(index));
    }

    fn register<'a>(
        &'a self,
        _k: &'a BandData,
        _i: &'a crate::relational_rules::Instance,
        r: &mut Register<'a>,
    ) {
        // Each failure goal exposes the witnesses of the negated
        // payoff condition through its `out` rule, including setup
        // atoms, on which we invoke default hooks for refutations.
        // Scan hints are a join order on fields of the witness vector.
        goal(r, "Node", &[24, 1], &[1]);
        goal(r, "Pipe", &[12, 24, 12, 1], &[0, 3, 2]);
        goal(r, "Spacing", &[12, 24, 12, 12, 4], &[0, 2, 4, 3]);
        goal(r, "Link", &[12, 12, 24, 24, 7, 11, 11], &[0, 4, 5, 1, 6]);
    }
}

fn goal(r: &mut Register, suffix: &str, widths: &'static [usize], scan: &'static [usize]) {
    let name = format!("Pay{suffix}");
    if !r.schema().preds.contains_key(&name) {
        return;
    }
    let rule = format!("pay{suffix}");
    let c = crate::band_claims::Claim::goal(&name, r.rank_w());
    r.add(&name, c, move |s| {
        let out = s.call(s.root(), &rule, Tm::zero(0));
        assert_eq!(out.witness.w(), widths.iter().sum::<usize>());
        for &j in scan {
            s.scan(out.witness.extract(widths[..j].iter().sum(), widths[j]));
        }
        s.invoke_all(out.atoms);
    });
    r.goals.push(name);
}

mod win;

pub(crate) use win::try_win;
