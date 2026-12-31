//! Interval stabbing. Choose minimum rank then input order. In gaps,
//! extend preceding winner (or first winner for leading gap).
//! Thus the chosen row stays chosen after restricting to any subset
//! still containing that row (including in gaps).

use super::*;
use std::{cmp::Reverse, collections::BinaryHeap};

pub(super) fn choose(spec: &Ledger, keys: &Column, ranks: &Column) -> Tm {
    let k = Tm::var(spec.decode.0, 0);
    let ts = [spec.lo, spec.hi].map(|t| t.at(spec.decode.1));
    let cols = crate::relational_algebra::Program::new(&[k], &ts).eval(keys.len(), &[keys]);
    let (ends, rows) = sweep(&cols[0], &cols[1], ranks);
    Table::lit(rows).row(Table::lit(ends).rank(spec.addr))
}

fn sweep(lo: &Column, hi: &Column, ranks: &Column) -> (Column, Column) {
    let n = lo.len();
    assert!(n > 0);
    let ids = lo.argsort();
    let mut starts = (0..n).map(|j| (lo.get(ids[j]), ids[j])).peekable();
    let one = Bv::new(lo.w(), 1);
    let max = Bv::ones(lo.w());

    let mut ends = Column::with_capacity(lo.w(), n);
    let mut rows = Column::with_capacity(bits(n), n);
    let mut x = starts.peek().unwrap().0.clone();
    let mut winner = usize::MAX;
    let mut heap: BinaryHeap<Reverse<(Bv, usize, Bv)>> = BinaryHeap::new();
    loop {
        while heap.peek().is_some_and(|Reverse((_, _, end))| *end < x) {
            heap.pop();
        }
        while let Some((_, i)) = starts.next_if(|t| t.0 == x) {
            let end = hi.get(i);
            assert!(x <= end, "inverted ledger interval row {i}");
            heap.push(Reverse((ranks.get(i), i, end)));
        }

        if let Some(Reverse((_, i, end))) = heap.peek() {
            if winner != *i {
                if winner != usize::MAX {
                    ends.push(&x.sub(&one));
                }
                winner = *i;
                rows.push(&Bv::new(bits(n), winner));
            }
            if *end != max && starts.peek().is_none_or(|t| t.0 > *end) {
                x = end.add(&one); // process end before next start
                continue;
            }
        }

        if let Some((z, _)) = starts.peek() {
            x = z.clone();
        } else {
            break;
        }
    }
    ends.push(&max);
    (ends, rows)
}
