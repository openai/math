//! Blocking all static-tune alternatives of a Note or PReach challenge.
//!
//! Often the candidate set here is large. Baseline retrograde scans
//! candidates and demands blockers in a deterministic priority.

use super::*;

#[derive(Clone, Copy)]
enum Goal {
    Note,
    Reach(usize, usize),
}

impl Need {
    pub(super) fn block_note(&mut self, p: &Phase, col: Col, n: Note) {
        let a = &p.a;
        let (sh, j) = a.slot(n.z, n.d);
        if !a.compatible(sh, col) {
            return;
        }
        let soft = !sh.seed && a.l.geo.open(n.z) && a.opts.quiet[n.p as usize];
        let list = &a.opts.pipe[soft as usize][n.p as usize];
        self.block(p, p.info(col), sh, list, j, Goal::Note);
    }

    pub(super) fn block_reach(&mut self, p: &Phase, col: Col, dir: usize, k: usize) {
        let c = p.info(col);
        assert!(!c.reach(dir, k));
        let a = &p.a;
        let (cell, q) = a.split_key(k);
        for sh in &a.shapes {
            if sh.cell[dir] != cell || !a.compatible(sh, col) {
                continue;
            }
            let list = &a.opts.end[a.side(dir)][q];
            self.block(p, c, sh, list, a.head(sh, dir), Goal::Reach(dir, k));
        }
    }

    /// Candidates are oriented to start at view slot j.
    fn block(
        &mut self,
        p: &Phase,
        c: Info,
        sh: &Shape,
        candidates: &[Oriented],
        j: usize,
        goal: Goal,
    ) {
        let a = &p.a;
        let want = if sh.seed { c.col.map(|x| a.site.e.p[x]) } else { None };
        let mut gates = [0u64; 6 * 16]; // dedup off requests within this call
        self.clash_seen.resize(a.cat.recs.len(), 0);

        'arc: for candidate in candidates {
            let o = candidate.undo(j);

            // Seed constraint.
            if want.is_some_and(|q| a.pipe(o, 0) != q) {
                continue;
            }

            // μ predecessor itself for loops.
            if let Goal::Reach(dir, k) = goal {
                if !sh.seed && a.key(sh, o, 1 - dir) == k {
                    continue;
                }
            }

            if a.incompatible(sh, c.col, o) {
                continue;
            }

            // Prefer the context-wide port blocker to gate demands:
            // especially if the blocker is a diagonal loss it can be
            // reused across a large number of columns.
            match self.clash_seen[o.id as usize] {
                1 => {}
                2 => continue,
                _ => {
                    if let Some((j, k)) = a.clash(o.id) {
                        self.clash(a, o.id, j, k);
                        self.clash_seen[o.id as usize] = 2;
                        continue;
                    }
                    self.clash_seen[o.id as usize] = 1;
                }
            }

            // Note blocker.
            for j in 0..6 {
                let q = a.pipe(o, j);
                let n = sh.notes[j] + q;
                if !c.gate(n) {
                    let entry = &mut gates[16 * j + q / 64];
                    let bit = 1u64 << (q % 64);
                    if *entry & bit == 0 {
                        *entry |= bit;
                        self.off(p, c.col, a.note(n));
                    }
                    continue 'arc;
                }
            }

            self.open(p, c, sh, o, goal);
        }
    }

    fn open(&mut self, p: &Phase, c: Info, sh: &Shape, o: Oriented, goal: Goal) {
        let a = &p.a;

        // Pre-state beat loss (before any more reachability demands).
        let b = a.beat(sh, o);
        if !p.st.pre.beat(a.l, b) {
            if a.site.e.track.unwrap().binary_search(&o.id).is_err() {
                self.port_beats.insert(o.id);
            } else {
                self.pre.insert(b);
            }
            return;
        }

        match goal {
            Goal::Note => {
                if let Some(block) = fail_reach(a, c, sh, o) {
                    self.apply(p, c.col, block);
                } else {
                    // No blocker left but loss of the beat this stage.
                    self.beat.insert(b);
                }
            }
            Goal::Reach(dir, _) => {
                // This arc actually in our graph, needs predecessor.
                assert!(!sh.seed);
                self.unreachable((c.col, dir, a.key(sh, o, 1 - dir)));
            }
        }
    }
}
