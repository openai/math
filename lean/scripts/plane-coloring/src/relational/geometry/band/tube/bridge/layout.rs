//! Preparing the public tables.

use super::*;

pub(super) struct Bar {
    pub sq: I,
    pub inc: Inc,
}

impl Bar {
    pub fn assign<T>(&self, ps: [Option<T>; 2]) -> [Option<T>; 4] {
        let mut out = from_fn(|_| None);
        for (j, x) in self.inc.u.into_iter().zip(ps) {
            out[j] = x;
        }
        out
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct Pg {
    pub bar: I, // index in bars
    pub p: [Option<I>; 2],
    pub gate: bool,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct Sg {
    pub bar: I,
    pub z: I,
    pub q: [I; 2],
    pub y: I,
}

pub(super) struct Here {
    pub pg: I,
    pub sg: I,
    pub open: I,
}

pub(super) struct Plan {
    pub bars: Vec<Bar>,
    pub pg: Vec<Pg>,
    pub sg: Vec<Sg>,
    pub rows: Vec<Here>,
}

/// Collect the distinct bars and rewrite their row references
fn bars(rows: &mut [Row]) -> Vec<Bar> {
    if rows.is_empty() {
        return vec![];
    }
    let mut wanted: BTreeMap<_, _> = BTreeMap::new();
    for r in rows.iter() {
        wanted.insert(r.bar, None);
    }
    let mut out = Vec::new();
    for sq in 0..source().sel.len() {
        for inc in square::solve::incidences(sq) {
            if let Some(ix) = wanted.get_mut(&inc.bar[0]) {
                *ix = Some(out.len());
                out.push(Bar { sq, inc: *inc });
            }
        }
    }
    for r in rows {
        r.bar = wanted[&r.bar].unwrap();
    }
    out
}

pub(super) fn grouped<X, Y: Copy + Ord>(xs: &[X], mut f: impl FnMut(&X) -> Y) -> (Vec<Y>, Vec<I>) {
    let mut v: Vec<_> = xs.iter().enumerate().map(|(i, x)| (f(x), i)).collect();
    v.sort_unstable();
    let mut ids = vec![0; xs.len()];
    let mut out = vec![];
    for (y, i) in v {
        if out.last() != Some(&y) {
            out.push(y);
        }
        ids[i] = out.len() - 1;
    }
    (out, ids)
}

fn partial<X>(xs: &[X], w: I, f: impl Fn(&X) -> [Option<I>; 4]) -> Partial {
    Partial {
        mask: from_fn(|j| tab(xs, 1, |x| f(x)[j].is_some() as I)),
        value: from_fn(|j| tab(xs, w, |x| f(x)[j].unwrap_or(0))),
    }
}

impl Plan {
    pub fn new(mut rows: Vec<Row>) -> Self {
        let bars = bars(&mut rows);
        let (pg, pid) = grouped(&rows, |r| Pg { bar: r.bar, p: r.p, gate: r.gate });
        let (sg, sid) = grouped(&rows, |r| Sg { bar: r.bar, z: r.z, q: r.q, y: r.y });
        let rows = rows
            .into_iter()
            .enumerate()
            .map(|(i, r)| Here { pg: pid[i], sg: sid[i], open: r.open })
            .collect();
        Self { bars, pg, sg, rows }
    }

    pub fn tables(&self) -> Bridge {
        Bridge {
            pg: tab(&self.rows, crate::relational_algebra::bits(self.pg.len()), |r| r.pg),
            sg: tab(&self.rows, crate::relational_algebra::bits(self.sg.len()), |r| r.sg),
            rank: tab(&self.rows, RANK_W, |r| r.open + 16),
            p: partial(&self.pg, PORT, |x| self.bars[x.bar].assign(x.p)),
            sq: tab(&self.sg, SQ, |x| self.bars[x.bar].sq),
            z: tab(&self.sg, ZONE, |x| x.z),
            q: partial(&self.sg, PIPE, |x| self.bars[x.bar].assign(x.q.map(Some))),
        }
    }
}
