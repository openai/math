//! Covering the initial cases. Start with exact pair-letter graphs and
//! their candidate words; turn each context into a Lost fact.

use crate::sixfold::*;
use std::collections::{BTreeMap, BTreeSet};

impl Solver {
    pub fn run(&self, script: &Script) {
        let p = &self.p;
        let mut gs = vec![];
        for (pos, plan) in script {
            let (k, x) = p.start(*pos);
            self.node(plan, k, x);
            gs.push(*pos);
        }
        p.cover(&gs);
        step!(p, done, p.ctx(0, 0));
    }

    /// Given Top(k,x), where x displays none of the negative markers,
    /// derive Lost(k).
    fn node(&self, plan: &Plan, k: K, x: S) {
        let p = &self.p;
        let mut root = Root { path: vec![], k, x };
        root.tighten(p);
        let group = root.shrink_by_symmetry(p);
        root.regular(self, &group, &plan.reg);
        let group = root.shrink_by_symmetry(p);
        let (k, x) = (root.k, root.x);
        match &plan.action {
            Action::Dead => p.dead(k, x),
            Action::Split(m, yes, no) => self.split(k, x, &group, *m, yes, no),
            Action::Solve(case) => self.solve_case(k, x, &group, case),
        }

        // k is lost. Transport that fact back through the path.
        for (old, new) in root.path.into_iter().rev() {
            step!(p, lostImplies, old, new);
        }
    }

    /// Ban singleton by a regular tile.
    fn regular_tile(&self, k: K, s: S) {
        let p = &self.p;
        let g = p.new_guide(Guide { k, ord: true, reg: true, prev: vec![] });
        step!(p, impliesRaw, k, k);
        assert!(self.tiles.deny(p, g, ((s, s), (s, s)), k));
        step!(p, banRegular, k, g, s);
    }

    fn split(&self, k: K, x: S, group: &[Sy], m: Mark, yes: &Plan, no: &Plan) {
        let p = &self.p;
        let (pos, neg) = p.context(k);

        // Positive branch (for m).
        let y = p.ctx(pos | m, neg);
        p.restrict(k, y, x);
        self.node(yes, y, x);

        // In fact every bit in the marker's orbit is impossible.
        // Decide them one by one (positive branch lost by symmetry,
        // all-negative branch will be lost recursively).
        let mut seen = 0;
        let mut pending = vec![];
        for &z in group {
            let m2 = z.mark(m);
            if m2 & seen != 0 {
                continue;
            }
            let y2 = p.ctx(pos | m2, neg | seen);
            if y2 != y {
                p.lost_transport(y2, y, z.inv());
            }
            pending.push((p.ctx(pos, neg | seen), m2));
            seen |= m2;
        }

        // Negative branch (none of the orbit).
        let n = p.ctx(pos, neg | seen);
        p.restrict(k, n, x);
        let mut remove = vec![];
        for w in p.words(x) {
            if w.mark() & seen != 0 {
                step!(p, banConflict, n, p.one(w), w);
                remove.push(w);
            }
        }
        self.node(no, n, p.trim_words(n, x, remove));

        for (k, m) in pending.into_iter().rev() {
            p.lost_cases(k, m);
        }
    }
}

/// Top(k,x); path of Implies facts reaching k.
struct Root {
    path: Vec<(K, K)>,
    k: K,
    x: S,
}

impl Root {
    fn tighten(&mut self, p: &Proof) {
        let k = p.tight(self.k, self.x);
        if k != self.k {
            p.restrict(self.k, k, self.x);
            self.path.push((self.k, k));
            self.k = k;
        }
    }

    /// Use all symmetries preserving k. If one sends w outside x, then w
    /// is impossible. x is already invariant under rotation and reversal;
    /// the loop need only look for color permutations. The new set is
    /// invariant under the whole group.
    fn shrink_by_symmetry(&mut self, p: &Proof) -> Vec<Sy> {
        let (k, x) = (self.k, self.x);
        let (pos, neg) = p.context(k);
        let perms: Vec<_> = Sy::colors()
            .iter()
            .copied()
            .filter(|z| z.mark(pos) == pos && z.mark(neg) == neg)
            .collect();
        let words = p.words(x);
        let mut remove = vec![];
        for &w in &words {
            if let Some(&z) = perms.iter().find(|z| words.binary_search(&z.word(w)).is_err()) {
                let s = p.one(w);
                let t = p.image(z, s);
                p.apart(x, t);
                step!(p, banTop, k, x, t);
                p.maps(z, k, k);
                step!(p, banMove, k, s, z, k, t);
                remove.push(w);
            }
        }
        self.x = p.trim_words(k, x, remove);
        self.tighten(p);
        perms.into_iter().flat_map(|z| (0..12).map(move |i| z.variant(i >= 6, i % 6))).collect()
    }

    /// Use regular tiles to ban whole orbits, tightening after removals.
    fn regular(&mut self, solver: &Solver, group: &[Sy], ws: &[Raw]) {
        let p = &solver.p;
        let mut current: BTreeSet<_> = p.words(self.x).into_iter().collect();
        let mut remove = vec![];
        for &w in ws {
            let k = self.k;
            let s = p.one(w);
            solver.regular_tile(k, s);

            let mut orbit = BTreeMap::new();
            for &z in group {
                orbit.entry(z.word(w)).or_insert(z);
            }
            for (v, z) in orbit {
                assert!(current.remove(&v));
                remove.push(v);

                if v != w {
                    let z = z.inv();
                    let t = p.back(z, s);
                    p.maps(z, k, k);
                    step!(p, banMove, k, t, z, k, s);
                }
            }

            // Delay generating the new Top fact until it changes
            // which markers are possible.
            if current.iter().fold(0, |m, v| m | v.mark()) != p.marks(self.x) {
                self.x = p.trim_words(k, self.x, std::mem::take(&mut remove));
                self.tighten(p);
            }
        }
        self.x = p.trim_words(self.k, self.x, remove);
    }
}
