//! Derivation witness.
//!
//! Allocate cells by clause, position, use (reason layout). Process
//! targets in order, doing unit propagation for each, emitting one
//! use at a time. Track for each derived fact the producer cell;
//! this dictates the sequence where each consumer cell must go in
//! the mark layout. Sort cells in each target by sequence, timestamp,
//! then cell index, putting the alarm's sequence last so the alarm
//! ends up at the very end of this target's segment.

use crate::sat::compiler::{benes, plan::*, proof::*};
use std::collections::HashMap;

pub struct Witness {
    pub n: usize,
    pub free: Bits,
    pub benes: Vec<Bits>,
    pub marks: Bits,
    pub runs: Bits,
    pub before: Bits,
    pub after: Bits,
    pub time_width: usize,
    pub time: Bits,
}

/// Cells of one use of a database clause.
#[derive(Clone, Copy)]
struct Cells {
    first: usize,
    stride: usize, // number of uses
    rows: usize,
}

impl Cells {
    fn at(self, row: usize) -> usize {
        self.first + self.stride * row
    }
}

/// Per database clause.
struct Slot {
    target: Option<usize>,
    rows: usize,
    uses: usize,
    next: usize,
}

fn allocate(p: &Proof, plan: &Plan, s: &Step, n: usize) -> (HashMap<Id, Slot>, Bits) {
    let t = plan.size(&s.targets);
    let clauses = || plan.concat(&s.targets).chain(plan.filtered(s));
    let mut slots = HashMap::new();
    for (k, i) in clauses().enumerate() {
        let target = (k < t).then_some(k);
        let uses = target.is_some() as usize; // seed
        let prev = slots.insert(i, Slot { target, rows: p.rows(i), uses, next: 0 });
        assert!(prev.is_none());
    }
    for (k, i) in plan.concat(&s.targets).enumerate() {
        for &(j, _) in p.reasons(i) {
            let slot = slots.get_mut(&j).unwrap();
            if let Some(t) = slot.target {
                assert!(t < k);
            }
            slot.uses += 1;
        }
    }
    let mut runs = Bits::new(n);
    let mut pos = 0;
    for i in clauses() {
        let slot = slots.get_mut(&i).unwrap();
        assert!(slot.uses != 0);
        slot.next = pos;
        for _ in 0..slot.rows {
            runs.set(pos, true);
            pos += slot.uses;
        }
    }
    assert_eq!(pos, n);
    (slots, runs)
}

struct Writer {
    slots: HashMap<Id, Slot>,
    src: Vec<u32>,
    marks: Bits,
    before: Bits,
    after: Bits,
    times: Vec<u32>,
    order: Vec<(u32, u32, u32)>, // temporary mark sequences
}

impl Writer {
    fn allocate(&mut self, i: Id) -> Cells {
        let slot = self.slots.get_mut(&i).unwrap();
        let first = slot.next;
        slot.next += 1;
        Cells { first, stride: slot.uses, rows: slot.rows }
    }

    /// One target proof.
    fn emit(&mut self, p: &Proof, t: Id, free: bool) {
        self.marks.set(self.src.len(), true);
        self.order.clear();

        let reasons = p.reasons(t);
        let mut producers = HashMap::with_capacity(p.rows(t) + reasons.len());

        // Seed sets up initial producers, time zero.
        let cells = self.allocate(t);
        for k in 0..cells.rows {
            let cell = cells.at(k);
            let seq = word(cell);
            if let Some(&lit) = p.lits(t).get(k) {
                producers.insert(lit, (seq, 0));
            }
            self.order.push((seq, 0, word(cell)));
        }

        // Hints then conflict
        assert!(!reasons.is_empty());
        let mut latest = 0;
        for (h, &(i, lit)) in reasons.iter().enumerate() {
            let cells = self.allocate(i);
            let conflict = h + 1 == reasons.len();
            if p.kind(i) == Kind::Goal {
                assert!(conflict && free);
            }

            let start = self.order.len();
            let mut pivot = None;
            let mut time = if conflict { latest + 1 } else { 0 };
            for k in 0..cells.rows {
                let cell = word(cells.at(k));
                let seq = match p.lits(i).get(k) {
                    None => cell, // bottom
                    Some(&l) if !conflict && l == lit => {
                        assert!(pivot.is_none());
                        pivot = Some(k);
                        cell
                    }
                    Some(l) => {
                        let (seq, t) = producers[l];
                        time = time.max(t + 1);
                        seq
                    }
                };
                self.order.push((seq, 0, cell));
            }
            latest = latest.max(time);

            let event = if conflict {
                cells.rows - 1
            } else {
                let k = pivot.expect("missing pivot literal");
                producers.insert(lit ^ 1, (word(cells.at(k)), time));
                k
            };
            for k in 0..cells.rows {
                let cell = cells.at(k);
                self.order[start + k].1 = time;
                self.before.set(cell, k > event);
                self.after.set(cell, k >= event);
                self.times[cell] = time;
            }
        }

        // Alarm is final position of final (latest) reason;
        // within that reason, cell index increases.
        let alarm_seq = self.order.last().unwrap().0;
        for (seq, _, _) in &mut self.order {
            if *seq == alarm_seq {
                *seq = u32::MAX;
            }
        }
        self.order.sort_unstable();
        self.src.extend(self.order.iter().map(|x| x.2));
    }
}

pub fn derive(p: &Proof, plan: &Plan, s: &Step, n: usize) -> Witness {
    let (slots, runs) = allocate(p, plan, s, n);
    let mut w = Writer {
        slots,
        src: Vec::with_capacity(n),
        marks: Bits::new(n),
        before: Bits::new(n),
        after: Bits::new(n),
        times: vec![0; n],
        order: Vec::new(),
    };
    let mut free = Bits::new(plan.size(&s.targets));
    for (k, i) in plan.concat(&s.targets).enumerate() {
        let global = p.lits(i).iter().all(|l| l & 2 == 0);
        free.set(k, global);
        w.emit(p, i, global);
    }
    let time_width = bits(*w.times.iter().max().unwrap());
    let mut time = Bits::new(n * time_width);
    for (i, t) in w.times.into_iter().enumerate() {
        time.lane(i, n, time_width, t);
    }

    assert_eq!(w.src.len(), n);
    Witness {
        n,
        free,
        benes: benes::controls(&mut w.src),
        marks: w.marks,
        runs,
        before: w.before,
        after: w.after,
        time_width,
        time,
    }
}
