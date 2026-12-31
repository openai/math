//! Resolution cache and eager full-mask propagation.

use super::*;

pub struct Engine<L> {
    pub(super) log: log::Log<L>,
    trie: trie::Trie,
    rows: Vec<Row>,
    pub(super) steps: u64,
}

struct Row {
    scope: Scope,
    full: Id,
    bundles: [Id; 6],
}

#[derive(Clone, Copy)]
pub(super) struct Bundle {
    pub scope: Scope,
    pub mask: Mask,
    pub proof: Id,
}

impl<L> Engine<L> {
    pub fn new() -> Self {
        Self { log: log::Log::new(), trie: trie::Trie::new(), rows: vec![], steps: 0 }
    }

    pub(super) fn into_log(self) -> log::Log<L> {
        self.log
    }

    pub fn stage(&mut self, stage: I) {
        self.log.stages.push((self.log.nodes.len(), stage));
    }

    pub fn cube(&self, i: Id) -> Cube {
        self.log.clause(i).cube
    }

    pub fn stats(&self) -> [u64; 4] {
        [
            self.steps,
            self.log.nodes.len() as u64,
            self.log.leaves.len() as u64,
            self.rows.len() as u64,
        ]
    }

    fn row(&mut self, cube: Cube) -> I {
        let scope = cube.scope();
        let e = self.trie.entry(cube, scope);
        if *e == NONE {
            *e = id(self.rows.len());
            self.log.cubes.push(cube);
            self.rows.push(Row { scope, full: NONE, bundles: [NONE; 6] });
        }
        *e as I
    }

    fn full(&mut self, row: I, proof: Id) {
        if self.rows[row].full != NONE {
            return;
        }
        self.rows[row].full = proof;
        // Contributes a singleton bit if the cube has a literal on
        // this pivot. Z must branch first; if any pipe literal required,
        // no point registering for Z.
        let cube = self.log.cubes[row];
        let mut ps = self.rows[row].scope & 63;
        if ps & 30 != 0 {
            ps &= !1;
        }
        for p in bits(ps as u64) {
            let child = self.row(cube.omit(p));
            self.offer(child, p, 1 << cube.a[p], |_| proof);
        }
    }

    /// Row must omit p unless mask ALL (request plain).
    /// Registers if new coverage. The callback constructs the new proof.
    fn offer(&mut self, row: I, p: I, mask: Mask, make: impl FnOnce(&mut log::Log<L>) -> Id) -> Id {
        let r = &self.rows[row];
        if r.full != NONE {
            return r.full;
        }
        let old = r.bundles[p];
        let prev = if old == NONE { 0 } else { self.log.clause(old).for_pivot(p) };
        if mask & !prev == 0 {
            return old;
        }

        let mut i = make(&mut self.log);
        let union = mask | prev;
        if union != mask {
            i = self.log.add(row, p, union, old, i);
        }
        if union == ALL {
            self.full(row, i);
        } else {
            self.rows[row].bundles[p] = i;
        }
        i
    }

    pub fn leaf(&mut self, c: Clause, leaf: L) {
        if c.mask == 0 {
            return;
        }
        assert!(c.pivot < 6 && (c.mask == ALL || c.cube.a[c.pivot] == ANY));
        let row = self.row(c.cube);
        self.offer(row, c.pivot, c.mask, |log| {
            let j = id(log.leaves.len());
            log.leaves.push(leaf);
            log.add(row, c.pivot, c.mask, NONE, j)
        });
    }

    pub(super) fn merge(&mut self, p: I, l: Id, r: Id) -> Id {
        let (a, b) = (self.log.clause(l), self.log.clause(r));
        let x = a.for_pivot(p);
        let y = b.for_pivot(p);
        let m = x | y;
        if x == m {
            return l;
        }
        if y == m {
            return r;
        }
        let row = self.row(a.cube.omit(p).and(b.cube.omit(p)));
        self.offer(row, p, m, |log| log.add(row, p, m, l, r))
    }

    /// Iterate applicable bundles for the requested pivots, unless
    /// finding a complete conflict.
    pub(super) fn read(&self, k: Cube, pivots: Scope, mut f: impl FnMut(I, Bundle)) -> Option<Id> {
        let mut best = (u32::MAX, NONE);
        self.trie.visit(0, &k, k.scope(), &mut |i| {
            let r = &self.rows[i];
            if r.full != NONE {
                best = best.min((weight(r.scope), r.full));
            } else if best.1 == NONE {
                for p in bits(pivots as u64) {
                    let b = r.bundles[p];
                    if b != NONE {
                        f(
                            p,
                            Bundle {
                                scope: r.scope,
                                mask: self.log.clause(b).for_pivot(p),
                                proof: b,
                            },
                        );
                    }
                }
            }
        });
        (best.1 != NONE).then_some(best.1)
    }

    pub fn blocked(&self, k: Cube) -> bool {
        self.read(k, 0, |_, _| {}).is_some()
    }
}
