//! Dyad deficits. Probe for one anchored shot in a beam.

use super::*;
use std::cell::Cell;

#[derive(Default)]
pub struct Pairs {
    /// (ctx,ty,x) → demanded gaps per y
    seen: BTreeMap<(I, I, I), Vec<Cell<u16>>>,
}

impl Pairs {
    pub fn finish(self) -> Vec<u64> {
        let mut out = vec![];
        for ((c, t, x), row) in self.seen {
            for (y, ds) in row.into_iter().enumerate() {
                for d in bits(ds.get() as u64) {
                    let id = c | q(t, x) << 24 | d << 36 | q(t, y) << 40;
                    out.push(id as u64);
                }
            }
        }
        out
    }

    pub fn probe<'a>(&'a mut self, g: &'a Grid, b: &Base, shot: I) -> Probe<'a> {
        let p: [Port; 4] = from_fn(|u| g.d.dom[u][b[u].unwrap()]);
        let vs = p.map(|p| &g.s.vertices[&p.i]);
        // permutations local index
        let via: [&[I]; 4] = from_fn(|u| ty(vs[u].t).perm[p[u].g.0].as_slice());
        let x: [I; 4] = from_fn(|u| via[u][g.w.xs[shot].p[u] as I]);
        let key = |u: I| (p[u].i, vs[u].t, x[u]);
        for u in 0..4 {
            self.seen.entry(key(u)).or_insert_with(|| vec![Cell::new(0); via[u].len()]);
        }
        let rows = from_fn(|u| {
            let d = vs[u].dyad.as_ref().unwrap();
            Row {
                via: via[u],
                ord: &d.ord,
                seen: &self.seen[&key(u)],
                gaps: &d.mat[d.ord[x[u]] * (d.ps.len() + 1)..],
                rev: p[u].g.rev(),
            }
        });
        Probe { rows, flip: arc_consistency::flip() }
    }
}

struct Row<'a> {
    via: &'a [I],
    ord: &'a [I],
    gaps: &'a [u16],
    seen: &'a [Cell<u16>],
    rev: bool,
}

pub struct Probe<'a> {
    rows: [Row<'a>; 4],
    flip: &'a [u16],
}

impl Probe<'_> {
    /// True when some queried gap is compatible (hence need shot block).
    /// If false we have demanded enough pair deficits.
    #[inline]
    pub fn needed(&self, y: &Shot, mut ds: u16) -> bool {
        for u in 0..4 {
            let r = &self.rows[u];
            let j = r.via[y.p[u] as I];
            let flip = |d: u16| if r.rev { self.flip[d as I] } else { d };
            let missing = flip(ds) & !r.gaps[r.ord[j]];
            if missing != 0 {
                let c = &r.seen[j];
                c.set(c.get() | missing);
                ds ^= flip(missing);
            }
            if ds == 0 {
                return false;
            }
        }
        true
    }
}
