//! Replay a parallel sweep step, at one endpoint.
//!
//! To trace deletions we work in coordinates of the proof: the angular
//! walk goes from phase of the anchor to phase + one. This isn't always
//! the solver's coordinate system (e.g. it can use states in a pin clock).
//!
//! Substeps and ranks relative to stage:
//!
//! 0. Unsupported notes (no serial occurrence). Available notes are the
//!    gates: projections of symbol candidates from the current column.
//! 1. Reach blockers (PReach). Use **pre** state beats, ports, gates.
//! 2. Lost beats. Cite ports or challenge with seed/mark or pin column.
//! 3. Lost notes. Challenge for corresponding arc, can now also use new
//!    beat losses.
//! 4. Lost pairs/symbols. Work backwards from here.

use super::*;

mod challenge;
mod graphs;
mod staff;

use graphs::*;
use staff::*;

type NoteReq = (Col, Note);
type ReachReq = (Col, usize, usize); // direction (0 backward), key
use std::collections::BTreeSet;

/// Gathered earlier requests of this stage.
#[derive(Default)]
struct Need {
    /// Static-tune cache for challenge processing. 1 free of port
    /// clashes, 2 has a clash with its pair already demanded, 0 unseen.
    clash_seen: Vec<u8>,
    beat: BTreeSet<Beat>, // post-dead
    pre: BTreeSet<Beat>,  // pre-dead
    port_beats: BTreeSet<u32>,
    port_pairs: BTreeSet<(u16, Gap, u16)>,
    reach: Vec<ReachReq>,
    reach_seen: BTreeSet<ReachReq>,
    off: BTreeSet<NoteReq>, // gated off
}

impl Need {
    fn unreachable(&mut self, req: ReachReq) {
        if self.reach_seen.insert(req) {
            self.reach.push(req);
        }
    }

    fn off(&mut self, p: &Phase, col: Col, n: Note) {
        let req = if col.is_some() && p.global(n) {
            (None, Note { d: p.a.l.geo.pin(n.z), ..n })
        } else {
            (col, n)
        };
        self.off.insert(req);
    }

    fn clash(&mut self, a: &Staff, id: u32, j: usize, k: usize) {
        let t = &a.cat.recs[id as usize].tune;
        self.port_pairs.insert((t[j], 2 * (k - j), t[k]));
    }
}

impl Desk<'_, '_> {
    pub(super) fn parallel(
        &mut self,
        i: Ep,
        trim: bool,
        stage: &Stage,
        post: &Snapshot,
        deletes: Deletes,
    ) {
        let l = self.l;
        let p = Phase::new(Staff::new(l, i), stage, trim);
        let mut need = Need::default();
        let mut notes = BTreeSet::new();

        for y in deletes.sym {
            self.out.add(l.symkey(y), stage.rank + 4, Why::SymNote, ep(i));
            notes.insert((None, l.project(i, y, l.geo.pin(l.z[y]))));
        }
        for pair @ Pair(x, d, y) in deletes.pair {
            self.out.add(l.pairkey(pair), stage.rank + 4, Why::PairNote, ep(i));
            notes.insert((Some(x), l.project(i, y, d)));
        }
        for (col, n) in notes {
            self.out.simple(l.notekey(i, col, n), stage.rank + 3, Why::NoteArcs);
            need.block_note(&p, col, n);
        }

        need.beat.extend(deletes.beat);
        // No current-stage beat requests produced after this.
        for b in std::mem::take(&mut need.beat) {
            assert_eq!(b.i, i);
            assert!(!post.beat(l, b));
            if stage.pre.beat(l, b) {
                self.explain_beat(&p, &mut need, b);
            } else {
                need.pre.insert(b);
            }
        }

        while let Some((col, dir, k)) = need.reach.pop() {
            let key = Bv::pack(&[l.colkey(col), ep(i), Bv::bool(dir == 1), p.a.encode_key(k)]);
            self.out.simple(key, stage.rank + 1, Why::PReach);
            need.block_reach(&p, col, dir, k);
        }

        for (col, n) in need.off {
            self.out.simple(l.notekey(i, col, n), stage.rank, Why::NoteSymbols);
            if !l.node() {
                self.note_selector(&p, n.p, n.z);
            }
            for &y in p.symbols(n.p, n.z) {
                self.no_arc(&stage.pre, col, y, n.d);
            }
        }

        assert!(need.beat.is_empty());
        self.wants.extend(need.pre.into_iter().map(Want::Beat));
        for id in need.port_beats {
            self.out.prior(l.portbeat(i, id), l.base, Pred::PortBeat);
        }
        for (x, d, y) in need.port_pairs {
            self.out.prior(l.portpair(i, x, d, y), l.base, Pred::PortPair);
        }
    }

    fn note_selector(&mut self, p: &Phase, q: u16, z: Z) {
        self.out.select(boundary::Sel::Note(ep(p.a.i), p.a.site.q(q), self.l.geo.encode(z)));
    }

    /// Reason for loss of Beat which *was* in the pre-state.
    fn explain_beat(&mut self, p: &Phase, need: &mut Need, b: Beat) {
        let a = &p.a;
        let key = self.l.beatkey(b);
        let rank = p.st.rank + 2;
        let rep = Oriented { id: b.id, offset: 0 };

        if let Some((j, k)) = a.clash(b.id) {
            // Pair at two slots missing at port node.
            self.out.add(key, rank, Why::BeatEdge, Bv::pack(&[slot(j), slot(k)]));
            need.clash(a, b.id, j, k);
        } else if p.pin {
            // Unconditional trim. Use arc in the one column directly.
            self.out.simple(key, rank, Why::BeatPin);
            let (sh, j) = a.slot(b.z, self.l.geo.pin(b.z));
            let c = p.info(None);
            let block = inner(a, c, sh, rep.undo(j)).expect("beat loss trim");
            need.apply(p, None, block);
        } else if let Some(&marks) = self.history.unmet.get(&b.id) {
            // Node: mark not covered by any allowed anchor.
            let m = choose(self.l, marks);
            let demand = self.l.mark(m);
            self.out.add(key, rank, Why::BeatMark, demand.clone());
            self.out.select(boundary::Sel::Mark(demand));

            for x in 0..self.l.count() {
                if self.l.obl.hit[x] >> m & 1 == 0 {
                    continue;
                }
                if !p.st.pre.pair(self.l, Pair::diag(x)) {
                    self.wants.insert(Want::Pair(Pair::diag(x)));
                    continue;
                }
                let c = p.info(Some(x));
                for d in 0..12 {
                    if self.l.mark_gap(neg(d)) >> m & 1 == 0 {
                        continue;
                    }
                    let (sh, j) = a.slot(b.z, d);
                    let o = rep.undo(j);
                    if sh.seed && a.pipe(o, 0) != x {
                        continue;
                    }
                    let block = inner(a, c, sh, o).expect("beat loss mark");
                    need.apply(p, Some(x), block);
                }
            }
        } else {
            // A slot has no support as a seed: challenge to anchor there.
            let missing = (0..6)
                .filter_map(|offset| {
                    let j = a.site.step(offset);
                    let o = Oriented { offset: offset as u8, ..rep };
                    let q = short(a.pipe(o, 0));
                    let z = self.l.geo.shift(b.z, j);
                    let sh = a.shape(z, 0);
                    let xs = p.symbols(q, z);

                    xs.iter()
                        .all(|&x| !p.st.pre.live[x] || inner(a, p.info(Some(x)), sh, o).is_some())
                        .then_some((xs.len(), j, o, q, z))
                })
                .min_by_key(|t| t.0);
            let (_, j, o, q, z) = missing.expect("beat loss seed");

            self.out.add(key, rank, Why::BeatSeed, slot(j));
            if !self.l.node() {
                self.note_selector(p, q, z);
            }
            for &x in p.symbols(q, z) {
                if p.st.pre.live[x] {
                    let c = p.info(Some(x));
                    let block = inner(a, c, a.shape(z, 0), o).unwrap();
                    need.apply(p, Some(x), block);
                } else {
                    self.wants.insert(Want::Symbol(x));
                }
            }
        }
    }
}

/// Arc blockers for a fixed beat known free of port pair clashes.
enum Inner {
    Static,
    Gate(usize),
    Reach(usize, usize),
}

#[inline]
fn closed(a: &Staff, c: Info, sh: &Shape, o: Oriented) -> Option<usize> {
    for j in 0..6 {
        let n = sh.notes[j] + a.pipe(o, j);
        if !c.gate(n) {
            return Some(n);
        }
    }
    None
}

fn fail_reach(a: &Staff, c: Info, sh: &Shape, o: Oriented) -> Option<Inner> {
    for dir in 0..2 {
        let k = a.key(sh, o, 1 - dir);
        if !c.reach(dir, k) {
            return Some(Inner::Reach(dir, k));
        }
    }
    None
}

fn inner(a: &Staff, c: Info, sh: &Shape, o: Oriented) -> Option<Inner> {
    if a.incompatible(sh, c.col, o) {
        return Some(Inner::Static);
    }
    if let Some(n) = closed(a, c, sh, o) {
        return Some(Inner::Gate(n));
    }
    fail_reach(a, c, sh, o)
}

impl Need {
    fn apply(&mut self, p: &Phase, col: Col, b: Inner) {
        match b {
            Inner::Static => {}
            Inner::Gate(n) => self.off(p, col, p.a.note(n)),
            Inner::Reach(dir, k) => self.unreachable((col, dir, k)),
        }
    }
}
use staff::Shape;
