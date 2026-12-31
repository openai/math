//! Compact raw dictionary interface to downstream consumers.

use super::*;

/// Entry list in (set ID, pipe) order.
/// Weighted sets used in raw derivation included too.
/// Each (set,q) occurs at most once; membership survives at a site iff
/// the entry exists and site open < until.
#[derive(Clone, Copy)]
pub struct Entries {
    pub set: Table,
    pub q: Table,
    pub until: Table,
    pub(super) key: Table,
}

/// Rectangle rows ordered by (square, zone, first endpoint q, second endpoint q).
/// Each row stands for a family of shots. Given diag:
/// * endpoint corners 0,3 if diag=0; 1,2 otherwise.
/// * middle corners 1,2 if diag=0; 0,3 otherwise.
#[derive(Clone, Copy)]
pub struct Rects {
    pub sq: Table,
    pub zone: Table,
    pub diag: Table,
    /// endpoint pipes
    pub q: [Table; 2],
    /// sets of middle pipes
    pub set: [Table; 2],
    pub(super) key: Table,
}

/// Whitelist for all demanded sites with rectangles and entries.
#[derive(Clone, Copy)]
pub struct Cover {
    pub rect: Rects,
    pub entry: Entries,
    pub(super) contexts: Table,
    pub(super) diagonal: Table,
}

/// Point in a rectangle.
#[derive(Clone, Copy)]
pub struct Point {
    /// row of cover.rect
    pub rect: Tm,
    /// middle entries, rows of cover.entry
    pub ix: [Tm; 2],
}

/// Unpack using an endpoint-or-middle index.
pub(super) fn unpack(shot: Tm, diag: Tm, middle: I) -> [Tm; 2] {
    from_fn(|i| {
        let q = |j: I| shot.extract(ZONE + j * PIPE, PIPE);
        let k = (3 * i) ^ middle;
        diag.mux(q(k ^ 1), q(k))
    })
}

impl Cover {
    pub fn diag(self, sq: Tm, zone: Tm) -> Tm {
        self.diagonal.row(self.contexts.rank(sq.app(zone)))
    }

    /// Deterministic cursor; intended to be used via `valid`, not by evaluation.
    pub fn decode(self, sq: Tm, shot: Tm) -> Point {
        let z = shot.extract(0, ZONE);
        let d = self.diag(sq, z);
        let [x, y] = unpack(shot, d, 0);
        let rect = self.rect.key.rank(sq.app(z).app(x).app(y));
        let q = unpack(shot, d, 1);
        Point { rect, ix: from_fn(|j| self.entry.key.rank(self.rect.set[j].row(rect).app(q[j]))) }
    }

    /// Reconstruct the shot.
    pub fn shot(self, p: Point) -> Tm {
        let z = self.rect.zone.row(p.rect);
        let d = self.rect.diag.row(p.rect);
        let [a, b] = self.rect.q.map(|col| col.row(p.rect));
        let [x, y] = p.ix.map(|i| self.entry.q.row(i));
        Tm::pack(&[z, d.mux(x, a), d.mux(a, x), d.mux(b, y), d.mux(y, b)])
    }

    /// The effect of T.Raw for p=decode(sq,shot).
    pub fn valid(self, open: Tm, sq: Tm, shot: Tm, p: Point) -> Tm {
        let mid = |j: I| {
            let i = p.ix[j];
            Tm::all(&[
                i.below(self.entry.q.n()),
                self.entry.set.row(i).eqb(self.rect.set[j].row(p.rect)),
                open.ult(self.entry.until.row(i)),
            ])
        };
        Tm::all(&[
            p.rect.below(self.rect.sq.n()),
            self.rect.sq.row(p.rect).eqb(sq),
            mid(0),
            mid(1),
            self.shot(p).eqb(shot),
        ])
    }
}

// Preparing public tables.
impl dict::Dict {
    pub fn cover(&self) -> Cover {
        let w = crate::relational_algebra::bits(self.sets.sets.len());

        let entries: Vec<_> = self
            .sets
            .sets
            .iter()
            .enumerate()
            .flat_map(|(i, v)| v.iter().map(move |&(q, t)| (i, q, t)))
            .collect();
        let n = entries.len();
        let set = tab(n, w, |i| entries[i].0);
        let q = tab(n, PIPE, |i| entries[i].1);
        let until = tab(n, RANK_W, |i| entries[i].2);
        let x = Tm::index(n);
        let key = Table::map(n, set.row(x).app(q.row(x)));
        let entry = Entries { set, q, until, key };

        let n = self.ctxs.len();
        let contexts = tab(n, SQ + ZONE, |i| self.ctxs[i].sq << ZONE | self.ctxs[i].zone);
        let diagonal = tab(n, 1, |i| self.ctxs[i].diag);

        let r = &self.rects;
        let ctx = |i: I| &self.ctxs[r[i].ctx];
        let n = r.len();
        let sq = tab(n, SQ, |i| ctx(i).sq);
        let zone = tab(n, ZONE, |i| ctx(i).zone);
        let diag = tab(n, 1, |i| ctx(i).diag);
        let q = from_fn(|j| tab(n, PIPE, |i| r[i].end[j]));
        let set = from_fn(|j| tab(n, w, |i| r[i].mid[j]));
        let x = Tm::index(n);
        let key = Table::map(n, sq.row(x).app(zone.row(x)).app(q[0].row(x)).app(q[1].row(x)));
        let rect = Rects { sq, zone, diag, q, set, key };

        Cover { rect, entry, contexts, diagonal }
    }
}
