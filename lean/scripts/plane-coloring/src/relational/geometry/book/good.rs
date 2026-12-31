//! Witnesses of atlas coverage: queen, isomorphisms, paired path exclusions.
//! A stage is 0 (after dedup+queen), 1 or 2. Two waves suffice.

use super::*;

mod holes;
mod ticket;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Pair {
    t: I,
    p: I,
    d: I,
    q: I,
}

impl Pair {
    fn at(s: &Square, i: I) -> Self {
        let c = s.corner(i);
        Self { t: c.t, p: c.p[0], d: s.gap(i), q: c.p[1] }
    }

    fn swap(self) -> Self {
        Self { t: self.t, p: self.q, d: neg(self.d), q: self.p }
    }

    fn turn(self, g: G) -> Self {
        Self { t: self.t, p: g.p(self.t, self.p), d: g.gap(self.d), q: g.p(self.t, self.q) }
    }

    fn orbit(self) -> (Self, G, I) {
        let mut best = (self, ID, 0);
        for &g in &ty(self.t).sym {
            let b = self.turn(g);
            best = best.min((b, g, 0)).min((b.swap(), g, 1));
        }
        best
    }
}

fn records(pack: &Pack, squares: &[I], last: impl Fn(I) -> I) {
    // Pair orbit representatives with their last live stage. Put type T first.
    let mut all = BTreeMap::new();
    for (i, &id) in squares.iter().enumerate() {
        let sq = &book().sq[id];
        sq.each(|c, _, _| {
            let b = Pair::at(sq, c).orbit().0;
            all.entry((b.t != T, b)).or_insert_with(|| last(i));
        });
    }
    let mut index = BTreeMap::new();
    let mut list = vec![];
    for ((_, b), k) in all {
        index.insert(b, list.len());
        list.push((b, k));
    }
    println!("orbit T prefix {}", list.iter().take_while(|(b, _)| b.t == T).count());
    pack.table("orbit", 30, &list, |w, &(b, k)| {
        w.q(b.t, b.p);
        w.put(4, b.d);
        w.q(b.t, b.q);
        w.put(2, k);
    });

    // One witness per corner (record id, map to representative, swap?).
    pack.table("projects", 4 * 28, squares, |w, &id| {
        let sq = &book().sq[id];
        for c in 0..4 {
            if sq.c[c].is_none() {
                w.put(28, 0);
            } else {
                let (b, g, j) = Pair::at(sq, c).orbit();
                w.put(16, index[&b]);
                w.put(11, g.0);
                w.put(1, j);
            }
        }
    });
}

pub(super) fn write(pack: &Pack, base: &Source, reps: Vec<I>) {
    let (squares, n1) = holes::run(pack, base, reps);
    records(pack, &squares, |i| {
        if i < base.sel.len() {
            2
        } else if i < n1 {
            1
        } else {
            0
        }
    });
    ticket::write(pack, &squares);
}
