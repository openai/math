//! Conflict-directed backjumping and learning.

use super::*;
use db::Bundle;
use std::cmp::Reverse;

#[derive(Default)]
struct Options {
    bundles: Vec<Bundle>,
    mask: Mask,
}

impl Options {
    fn clear(&mut self) {
        self.mask = 0;
        self.bundles.clear();
    }
    fn add(&mut self, b: Bundle) {
        self.mask |= b.mask;
        self.bundles.push(b);
    }

    /// Pick cover and combine order.
    fn choose(&mut self) -> Scope {
        let mut scope = self.bundles.iter().fold(0, |s, b| s | b.scope);
        // Greedily drop assumptions. Context literals more expensive.
        for i in (0..16).rev() {
            let bit = 1 << i;
            if scope & bit != 0
                && self.bundles.iter().filter(|b| b.scope & bit == 0).fold(0, |m, b| m | b.mask)
                    == self.mask
            {
                scope ^= bit;
                self.bundles.retain(|b| b.scope & bit == 0);
            }
        }
        let key = |b: &Bundle| (weight(b.scope), b.proof);
        let mut need = self.mask;
        let mut n = 0;
        while need != 0 {
            let i = (n..self.bundles.len())
                .min_by_key(|&i| {
                    let b = self.bundles[i];
                    (Reverse((b.mask & need).count_ones()), key(&b))
                })
                .unwrap();
            self.bundles.swap(n, i);
            need &= !self.bundles[n].mask;
            n += 1;
        }
        self.bundles.truncate(n);
        self.bundles.sort_unstable_by_key(key);
        scope
    }
}

enum Decision {
    Found(Id),
    Try(I, Mask),
}

impl<L> Engine<L> {
    fn decide(&mut self, k: Cube, vars: Scope, os: &mut [Options]) -> Decision {
        let mut pivots = vars & !k.scope();
        if pivots & 1 != 0 {
            pivots = 1;
        }

        for o in &mut *os {
            o.clear();
        }
        if let Some(i) = self.read(k, pivots, |p, b| os[p].add(b)) {
            return Decision::Found(i);
        }

        assert_ne!(pivots, 0, "tube: no conflict at {:?}", k);
        let missing = bits(pivots as u64).map(|p| os[p].mask.count_zeros()).min().unwrap();
        let p = bits(pivots as u64)
            .filter_map(|p| {
                let o = &mut os[p];
                if o.mask.count_zeros() != missing {
                    return None;
                }
                let scope = o.choose();
                Some((weight(scope), o.bundles.len(), p))
            })
            .min()
            .unwrap()
            .2;
        let o = &os[p];
        if missing != 0 {
            return Decision::Try(p, !o.mask);
        }

        let i = o.bundles.iter().map(|b| b.proof).reduce(|l, r| self.merge(p, l, r)).unwrap();
        assert_eq!(self.log.clause(i).for_pivot(p), ALL);
        Decision::Found(i)
    }

    fn solve(
        &mut self,
        k: Cube,
        vars: Scope,
        os: &mut [Options],
        at_z: &mut impl FnMut(&mut Self, u8),
    ) -> Id {
        self.steps += 1;
        let (p, mut mask) = match self.decide(k, vars, os) {
            Decision::Found(i) => return i,
            Decision::Try(p, m) => (p, m),
        };
        assert!(mask >> ANY == 0, "branch beyond valid domain");
        let mut child = k;
        while mask != 0 {
            let v = mask.trailing_zeros() as u8;
            mask &= mask - 1;
            child.a[p] = v;
            if p == Z {
                at_z(self, v);
            }
            let i = self.solve(child, vars, os, at_z);
            if self.cube(i).a[p] == ANY {
                return i;
            }
        }

        let Decision::Found(i) = self.decide(k, vars, os) else { panic!("tube: lost blocker") };
        i
    }

    /// Start without y literals; d may be fixed. Branch on z first,
    /// with hook (may add more plain constraints involving y pipes).
    pub fn refute(&mut self, k: Cube, gap: bool, mut at_z: impl FnMut(&mut Self, u8)) -> Id {
        self.solve(k, if gap { 63 } else { 31 }, &mut <[Options; 6]>::default(), &mut at_z)
    }
}
