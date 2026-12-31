//! Derivations of initial candidate bounds; coverage of graphs.

use crate::sixfold::{B, K, Mark, PAIR_BITS, Proof, Raw, S, Sy, cardinality_bits};
use std::collections::HashMap;

const TRIPLE_BITS: Mark = cardinality_bits(3);
fn pal(x: usize) -> B<6> {
    B(x as u64)
}
fn j(x: usize) -> B<3> {
    B(x as u64)
}

fn bits(mut m: Mark) -> impl Iterator<Item = usize> {
    std::iter::from_fn(move || {
        if m == 0 {
            return None;
        }
        let p = m.trailing_zeros() as usize;
        m &= m - 1;
        Some(p)
    })
}

fn conflict(i: usize, p: usize, q: usize) -> bool {
    p | q == 63 || ((i == 1 || i == 5) && p & q != 0) || (i == 3 && (p | q).count_ones() > 4)
}

/// Establish unary / binary tests; return permitted letter masks.
fn alphabet(db: &Proof, k: K, x: Mark, y: Mark) -> Mark {
    let mut m = (PAIR_BITS | TRIPLE_BITS) & !y;
    step!(db, cand_alphabet, k, x, y);
    for q in bits(m & TRIPLE_BITS) {
        if let Some(p) = bits(x).find(|&p| p & q == p) {
            step!(db, cand_alphabet_trim, k, x, y, m, pal(p), pal(q));
            m &= !(1 << q);
        }
    }
    m
}

fn compat(db: &Proof, i: usize, p: usize) -> Mark {
    let mut m: Mark = !0;
    step!(db, cand_compat, j(i), pal(p));
    if p != 0 {
        for q in bits(PAIR_BITS | TRIPLE_BITS) {
            if conflict(i, p, q) {
                step!(db, cand_compat_trim, j(i), pal(p), m, pal(q));
                m &= !(1 << q);
            }
        }
    }
    m
}

struct Test {
    i: usize,
    pat: Raw,
    masks: [Mark; 5],
    allowed: Mark,
}

#[derive(Default)]
struct Search {
    alphabet: Mark,
    compat: HashMap<(usize, usize), Mark>,
    tests: Vec<Test>,
    words: Vec<Raw>,
}

impl Search {
    /// Grow candidate words by the test rules.
    /// At each step we extend slot 0, then rotate by one.
    /// Log the nodes postorder to derive coverage once we have the target set.
    fn branch(&mut self, db: &Proof, i: usize, pat: Raw) {
        if i == 6 {
            self.words.push(pat);
            return;
        }
        let masks = [1, 2, 3, 4, 5].map(|d| {
            let p = pat.slot(d);
            *self.compat.entry((d, p)).or_insert_with(|| compat(db, d, p))
        });
        let allowed = masks.iter().fold(self.alphabet, |x, y| x & y);
        for q in bits(allowed) {
            let child = Raw(pat.0 | q as u64).rot();
            self.branch(db, i + 1, child);
        }
        self.tests.push(Test { i, pat, masks, allowed });
    }
}

impl Proof {
    /// For a pair graph, create the exact-pairs context and derive
    /// Top for the candidate word set.
    pub fn start(&self, x: Mark) -> (K, S) {
        assert_eq!(x & !PAIR_BITS, 0);
        let y = PAIR_BITS ^ x;
        let k = self.ctx(x, y);
        let a = alphabet(self, k, x, y);
        let mut search = Search { alphabet: a, ..Search::default() };
        search.branch(self, 0, Raw(0));

        let s = self.set(search.words.iter().copied());
        for w in search.words {
            let t = self.one(w);
            self.sub(t, s);
            step!(self, cand_leaf, k, s, w, t);
        }
        for Test { i, pat, masks: [b, c, e, f, g], mut allowed } in search.tests {
            step!(self, cand_test, k, s, j(i), pat, a, b, c, e, f, g);
            // Cite already-solved children to empty out all pending branches.
            for q in bits(allowed) {
                step!(self, cand_step, k, s, j(i), pat, allowed, pal(q));
                allowed &= !(1 << q);
            }
        }
        step!(self, cand_finish, k, s);
        (k, s)
    }

    /// Given Lost of each solved exact-pairs context, derive Lost(ctx(0,0)).
    /// We expect solved graphs, degree and initial dead tests to suffice
    /// up to symmetries.
    pub fn cover(&self, solved: &[Mark]) {
        let mut done = HashMap::new();
        for &x in solved {
            let y = PAIR_BITS ^ x;
            done.insert((x, y), self.ctx(x, y));
        }
        cover(self, &mut done, 0, 0);
    }
}

fn cover(db: &Proof, done: &mut HashMap<(Mark, Mark), K>, x: Mark, y: Mark) {
    if done.contains_key(&(x, y)) {
        return;
    }
    let k = db.ctx(x, y);
    for &sy in Sy::colors() {
        if let Some(&t) = done.get(&(sy.mark(x), sy.mark(y))) {
            db.lost_transport(k, t, sy);
            return;
        }
    }

    if !degree(db, k, x, y) {
        if let Some(p) = bits(PAIR_BITS ^ (x | y)).next() {
            cover(db, done, x | (1 << p), y);
            cover(db, done, x, y | (1 << p));
            db.lost_cases(k, 1 << p);
        } else {
            let (_, s) = db.start(x);
            db.dead(k, s);
        }
    }
    done.insert((x, y), k);
}

/// If four neighbors already present, derive Lost.
fn degree(db: &Proof, k: K, x: Mark, y: Mark) -> bool {
    let singletons = cardinality_bits(1);
    for a in bits(singletons) {
        let neighbors: Vec<_> = bits(singletons).filter(|&b| x & (1 << (a | b)) != 0).collect();
        if neighbors.len() > 3 {
            step!(db, cand_degree_zero, k, pal(a));
            let mut n = 0;
            for b in neighbors {
                step!(db, cand_degree_step, k, x, y, pal(a), pal(n), pal(b));
                n |= b;
            }
            step!(db, cand_degree_lost, k, pal(a), pal(n));
            return true;
        }
    }
    false
}
