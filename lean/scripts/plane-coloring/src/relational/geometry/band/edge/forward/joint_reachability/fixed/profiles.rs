//! Positive blockers for packing. Precompute hints: two bits per
//! stop label on an available cheaper charge (by projection).
use super::*;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Stop {
    Pipe(I, I),
    Ray(I),
}

/// Side (0/1 for ray), then stop test.
pub(super) type Mark = (I, Stop);
pub(super) type Hints = Vec<Vec<(u32, u8, u8)>>; // ray,gap,hints

pub(super) fn pipe(sp: I, x: I, j: I) -> I {
    (book().sp[sp][j].t << 10) | rays()[x].q[j]
}

pub(super) fn hints(ir: &IR, p: dynamic::Profile) -> Hints {
    let projected = p.projected().map(|tab| {
        let col = tab.data();
        (0..col.len()).map(|i| col.word(i, 0) as I).collect::<std::collections::HashSet<_>>()
    });
    ir.clauses
        .iter()
        .enumerate()
        .map(|(i, c)| {
            let y = rays()[c.y];
            let mut rows: Vec<_> = c
                .blockers
                .iter()
                .chain(&c.outlets)
                .map(|&(x, d)| {
                    let mark = (0..2)
                        .filter(|&j| {
                            let t = book().sp[c.sp][j].t;
                            let q = pipe(c.sp, x, j);
                            !source().pair[t][y.q[j]][d].get(rays()[x].q[j])
                                || projected[j].contains(&((i << 16) | (q << 4) | d))
                        })
                        .fold(0u8, |a, j| a | (1 << j));
                    (small(x), d as u8, mark)
                })
                .collect();
            rows.sort_unstable();
            rows
        })
        .collect()
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct Allow {
    pub base: [I; 2],
    pub code: [I; 2],
}
