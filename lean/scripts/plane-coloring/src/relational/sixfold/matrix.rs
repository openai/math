//! Peel a grid to a fixed point, using one-phase tiles.

use crate::sixfold::*;

/// Given Implies(base,q) and a single-phase guide with no regular
/// flag. Target is nonempty, within columns.
///
/// Return remaining cells. Establish No for every other cell.
pub fn matrix(p: &Proof, tiles: &Tiles, q: K, f: F) -> Vec<Edge> {
    let Frame { g, left, right, target } = p.frame(f);
    let ord = p.guide(g).ord;
    let (pos, neg) = p.context(q);

    let mut rows: Vec<_> = p.words(left).into_iter().map(|w| Line::new(p, w, right)).collect();
    let mut cols: Vec<_> = p.words(right).into_iter().map(|w| Line::new(p, w, left)).collect();
    let mut cells = Vec::with_capacity(rows.len() * cols.len());
    for i in 0..rows.len() {
        for j in 0..cols.len() {
            cells.push((i, j));
        }
    }

    let ts = p.words(target);
    let goal: Vec<_> = cols.iter().map(|c| ts.binary_search(&c.w).is_ok()).collect();

    loop {
        let n = cells.len();

        // Retire each row missing the target.
        if right != target {
            let mut seen = vec![false; rows.len()];
            let mut live = vec![false; rows.len()];
            for &(i, j) in &cells {
                live[i] |= goal[j];
            }
            cells.retain(|&(i, j)| {
                if live[i] {
                    return true;
                }
                let u = rows[i].hit;
                if !seen[i] {
                    p.no_cols(f, u, target);
                    seen[i] = true;
                }
                step!(p, retire, f, u, cols[j].hit);
                false
            });
        }

        // Now compute supplies of neighbor sets.
        for line in rows.iter_mut().chain(&mut cols) {
            line.now.clear();
            line.supply = [0; 6];
        }
        for &(i, j) in &cells {
            rows[i].add(cols[j].w);
            cols[j].add(rows[i].w);
        }

        // Simultaneous peel.
        cells.retain(|&(i, j)| {
            let r = &mut rows[i];
            let c = &mut cols[j];
            if !tiles.fast(pos, neg, ord, r.w, c.supply, c.w, r.supply) {
                return true;
            }
            let a = c.bound(p, |v, x, y| p.left(f, v, x, y));
            let b = r.bound(p, |u, x, y| p.right(f, u, x, y));
            let tie = ((r.hit, a), (c.hit, b));
            assert!(tiles.deny(p, g, tie, q));
            p.peel(f, tie);
            false
        });

        if n == cells.len() {
            break;
        }
    }

    cells.into_iter().map(|(i, j)| (rows[i].w, cols[j].w)).collect()
}

/// For each column we may tighten the bound on left cluster given that
/// column: what remains is an upper bound, since all other cells in
/// the column have been ruled out. And similarly for each row.
///
/// We generate such tightenings lazily, only for bounds used in a
/// successful peel; and reuse a stale bound if its supply is the same.
struct Line {
    w: Raw,
    hit: S,
    now: Vec<Raw>,
    supply: Supply,
    cap: S,
    proved: bool,
}

impl Line {
    fn new(p: &Proof, w: Raw, cap: S) -> Line {
        Line { w, hit: p.one(w), now: vec![], supply: [0; 6], cap, proved: false }
    }

    fn add(&mut self, w: Raw) {
        self.now.push(w);
        for (x, y) in self.supply.iter_mut().zip(w.supply()) {
            *x |= y;
        }
    }

    fn bound(&mut self, p: &Proof, update: impl FnOnce(S, S, S)) -> S {
        let next =
            if p.supply(self.cap) == self.supply { self.cap } else { p.of_sorted(&self.now) };
        if next != self.cap || !self.proved {
            update(self.hit, self.cap, next);
            self.cap = next;
            self.proved = true;
        }
        next
    }
}
