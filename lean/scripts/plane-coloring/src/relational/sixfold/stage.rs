//! Work under a fixed context.

use crate::sixfold::matrix::matrix;
use crate::sixfold::*;
use std::collections::{BTreeSet, HashMap, HashSet};

mod jump;

impl Solver {
    /// Given Top(k,x), derive Lost(k).
    pub(crate) fn solve_case(&self, k: K, x: S, group: &[Sy], plan: &Case) {
        let p = &self.p;
        step!(p, isoTop, k, x);
        step!(p, isoLocal, k, x);
        for &z in group {
            p.maps(z, k, k);
        }
        let mut s = Stage {
            p,
            tiles: &self.tiles,
            k,
            group,
            x,
            domains: Part::new(p, x),
            blocks: Part::new(p, x),
        };
        for cut in &plan.cuts {
            match cut {
                Cut::Block(words) => s.cut(true, words),
                Cut::Zone(words) => s.cut(false, words),
            }
        }
        if let Some(jump) = &plan.jump {
            s.jump(jump);
        }
        p.dead(k, s.x);
    }
}

struct Stage<'a> {
    p: &'a Proof,
    tiles: &'a Tiles,
    k: K,
    /// Symmetries preserving context. Also (at main step
    /// boundaries) preserving x and permuting both partitions.
    group: &'a [Sy],
    /// Top; displays no negative markers.
    x: S,
    /// Global Iso.
    domains: Part,
    /// Local Iso; finer than domains.
    blocks: Part,
}

#[derive(Default)]
struct Part {
    sets: BTreeSet<S>,
    who: HashMap<Raw, S>,
}

impl Part {
    fn new(p: &Proof, x: S) -> Self {
        let mut part = Part::default();
        part.add(p, x);
        part
    }

    fn add(&mut self, p: &Proof, d: S) {
        assert!(!d.empty() && self.sets.insert(d));
        for w in p.words(d) {
            self.who.insert(w, d);
        }
    }

    fn get(&self, w: Raw) -> S {
        self.who[&w]
    }

    fn within(&self, p: &Proof, d: S) -> BTreeSet<S> {
        p.words(d).into_iter().map(|w| self.get(w)).collect()
    }

    /// Return those split nontrivially by this list (of distinct words in x).
    fn crossed(&self, p: &Proof, words: &[Raw]) -> Vec<S> {
        let mut count = std::collections::BTreeMap::new();
        for &w in words {
            *count.entry(self.get(w)).or_insert(0) += 1;
        }
        count.into_iter().filter_map(|(d, n)| (n < p.len(d)).then_some(d)).collect()
    }

    fn divide(&mut self, p: &Proof, d: S, a: S, b: S) {
        assert!(self.sets.remove(&d));
        assert_eq!(p.len(d), p.len(a) + p.len(b));
        self.add(p, a);
        self.add(p, b);
    }

    /// Given Iso(s), refine by s.
    fn refine(&mut self, p: &Proof, k: K, local: bool, s: S, crossed: Vec<S>) {
        for d in crossed {
            let a = p.inter(d, s);
            let b = p.minus(d, a);
            if a != s {
                p.meet(d, s);
                step!(p, isoMeet, k, local, d, s, a);
            }
            p.split(d, a, b);
            step!(p, isoDiff, k, local, d, a, b);
            self.divide(p, d, a, b);
        }
    }

    fn delete(&mut self, p: &Proof, words: &[Raw]) {
        let old_len = self.sets.iter().map(|&d| p.len(d)).sum::<usize>();
        for w in words {
            let d = self.who.remove(w).unwrap();
            self.sets.remove(&d);
        }
        assert_eq!(self.sets.iter().map(|&d| p.len(d)).sum::<usize>() + words.len(), old_len,);
    }
}

impl Stage<'_> {
    fn partition(&self, local: bool) -> &Part {
        if local { &self.blocks } else { &self.domains }
    }

    /// Isolate the cut within each affected part; then refine.
    fn cut(&mut self, local: bool, words: &[Raw]) {
        let (p, k) = (self.p, self.k);
        let g = p.basic(k, local);
        let q = p.tight(k, self.x);

        let cut: HashSet<_> = words.iter().copied().collect();
        let mut test = vec![];
        let mut reps = Representatives::default();
        for d in self.partition(local).crossed(p, words) {
            let a = p.set(p.words(d).into_iter().filter(|w| cut.contains(w)));
            let f = p.exit(g, a, d);
            if local {
                self.solve(q, f);
            } else {
                self.zoom(q, f, &mut reps);
            }
            step!(p, isolate, k, local, f);

            // Either side of the split suffices for refinement; prefer smaller.
            let t = p.frame(f).target;
            if p.len(a) <= p.len(t) {
                test.push(a);
            } else {
                step!(p, isoDiff, k, local, d, a, t);
                test.push(t);
            }
        }

        for t in test {
            self.apply_orbit(local, t);
        }
        if !local {
            self.trim();
        }
    }

    fn solve(&self, q: K, f: F) {
        assert!(matrix(self.p, self.tiles, q, f).is_empty());
        self.p.close(f);
    }

    /// Solve exit using smaller subproblems by block pairs.
    fn zoom(&self, q: K, f: F, reps: &mut Representatives) {
        let p = self.p;
        let Frame { g, left, right, target } = p.frame(f);
        let mut rows = vec![];
        let mut targets = vec![];
        for i in self.blocks.within(p, right) {
            let u = p.inter(left, i);
            let v = p.inter(target, i);
            if !u.empty() {
                rows.push((i, u));
            }
            if !v.empty() {
                targets.push((i, v));
            }
        }
        rows.sort_by_key(|&(_, u)| p.first(u));
        targets.sort_by_key(|&(_, v)| p.first(v));

        for &(i, u) in &rows {
            // Establish Meet only if some zoom requires it.
            let mut met = false;
            for &(j, v) in &targets {
                if u == i && v == j {
                    // Whole blocks: can reuse even with reversal.
                    if let Some(z) = reps.find(self, i, j) {
                        p.pull_avoid(self.k, z, i, j);
                    } else {
                        let sub = p.field(g, i, j, j);
                        self.solve(q, sub);
                        p.avoid(sub, i, j);
                    }
                    step!(p, fromAvoid, f, i, j);
                } else {
                    if !met {
                        p.meet(left, i);
                        met = true;
                    }
                    let sub = p.field(g, u, j, v);
                    self.solve(q, sub);
                    p.sub(v, j);
                    step!(p, zoom, f, sub, i);
                }
            }
        }

        let us: Vec<_> = rows.into_iter().map(|(_, u)| u).collect();
        let vs: Vec<_> = targets.into_iter().map(|(_, v)| v).collect();
        p.combine_grid(f, &us, &vs);
    }

    /// Refine by all symmetry images of a set known isolated.
    fn apply_orbit(&mut self, local: bool, t: S) {
        let (p, k) = (self.p, self.k);
        let words = p.words(t);
        for &z in self.group {
            let moved: Vec<_> = words.iter().map(|&w| z.word(w)).collect();
            let cross = self.partition(local).crossed(p, &moved);
            if cross.is_empty() {
                continue;
            }

            let s = p.set(moved);
            if s != t {
                let z = z.inv();
                assert_eq!(p.image(z, s), t);
                step!(p, isoMove, k, local, s, z, t);
            }

            if local {
                self.blocks.refine(p, k, true, s, cross);
            } else {
                self.domains.refine(p, k, false, s, cross);
                self.within(s);
            }
        }
    }

    /// Keep blocks inside domains after global refinement by s.
    fn within(&mut self, s: S) {
        let p = self.p;
        let cross = self.blocks.crossed(p, &p.words(s));
        if !cross.is_empty() {
            step!(p, isoLocal, self.k, s);
            self.blocks.refine(p, self.k, true, s, cross);
        }
    }

    /// Test each domain. In particular, rotation must preserve
    /// viable domains (here it permutes all domains).
    fn trim(&mut self) {
        let (p, k) = (self.p, self.k);
        let mut bad = vec![];
        for &d in &self.domains.sets {
            if p.fails(k, d) {
                p.missing(k, d);
                step!(p, banMissing, k, d);
                bad.push(d);
            } else if self.domains.get(p.first(d).rot()) != d {
                let x = p.image(ROT, d);
                p.apart(d, x);
                step!(p, banRotate, k, d, x);
                bad.push(d);
            }
        }
        if !bad.is_empty() {
            bad.sort_by_key(|&d| p.first(d));
            let b = p.aggregate(&bad, &|u, l, r| step!(p, banSplit, k, u, l, r));
            self.x = p.trim(k, self.x, b);
            let words = p.words(b);
            self.domains.delete(p, &words);
            self.blocks.delete(p, &words);
        }
    }
}

impl Sy {
    fn edge(self, (x, y): Edge) -> Edge {
        let (u, v) = if self.rev() { (y, x) } else { (x, y) };
        (self.word(u), self.word(v))
    }
}

/// For ordered block pairs, symmetry to a representative. This
/// includes reversal symmetries (transpose).
#[derive(Default)]
struct Representatives(HashMap<(S, S), Sy>);

impl Representatives {
    /// None means this is a new representative.
    fn find(&mut self, st: &Stage, i: S, j: S) -> Option<Sy> {
        if let Some(&z) = self.0.get(&(i, j)) {
            return Some(z);
        }
        let witness = (st.p.first(i), st.p.first(j));
        for &z in st.group {
            let (a, b) = z.edge(witness);
            self.0.entry((st.blocks.get(a), st.blocks.get(b))).or_insert_with(|| z.inv());
        }
        None
    }
}
