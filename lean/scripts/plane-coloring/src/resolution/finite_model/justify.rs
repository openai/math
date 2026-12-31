//! Find justifications of SAT input clauses (and goals).
//!
//! Each has an ID from the bridge metadata giving a rule instance. We
//! find the direction and the BACK witnesses (if reverse). We leave
//! actual generation of the FWD certificates to the witness step,
//! which works with columns.
//!
//! Group by ID: one rule instance may e.g. generate many binary clauses,
//! and we don't want to evaluate the entire body for each.

use crate::finite_model::{
    bridge::{Bridge, Signed, idx},
    interface::Row,
    num::Num,
    schema::{D, Eval, Interval, Schema, keyed},
};
use std::collections::HashMap;

/// BACK: a leaf of D, and indices for the loops on the way there.
/// Leaves numbered statically (syntactic lit nodes, left to right).
#[derive(Clone)]
pub struct Path {
    pub leaf: u32,
    pub indices: Box<[Num]>,
}

pub fn leaf_count(d: &D) -> u32 {
    match d {
        D::Lit(_) => 1,
        D::Or(a, b) => leaf_count(a) + leaf_count(b),
        D::Guard(_, a) | D::Loop(_, _, a) => leaf_count(a),
    }
}

pub struct Reverse {
    pub path: Path,
    pub offset: u32, // clause position matching negation of leaf
}

#[derive(Default)]
pub struct Justification {
    pub reason: u32,      // old input ID (into Bridge)
    pub head_offset: u32, // if rule has head
    pub reverse: Option<Reverse>,
    pub cost: usize, // for splitting witness jobs, rough heuristic
}

impl Justification {
    /// Zero for forward; leaf+1 for reverse.
    pub fn direction(&self) -> u32 {
        self.reverse.as_ref().map_or(0, |r| r.path.leaf + 1)
    }

    pub fn key(&self, b: &Bridge) -> (u32, u32) {
        (b.reason(self.reason).rule.id, self.direction())
    }
}

/// Walk a D tree on a single row. Visit active leaves, tracking path
/// indices and adding up an estimate for FWD cost.
///
/// Cost counts lit nodes (even under false guard: could be active elsewhere
/// in the column), plus loop nodes and iterations (child rows; inactive loops zero).
struct Walk<'a, F> {
    s: &'a Schema,
    indices: Vec<Num>,
    cost: usize,
    visit: F,
}

impl<F: FnMut(Signed, u32, &[Num])> Walk<'_, F> {
    /// Returns leaf counter after d.
    fn walk(&mut self, ev: &mut Eval, d: &D, active: bool, start: u32) -> u32 {
        match d {
            D::Lit(l) => {
                if active {
                    (self.visit)(ev.lit(self.s, l), start, &self.indices);
                }
                self.cost += 1;
                start + 1
            }
            D::Or(a, b) => {
                let next = self.walk(ev, a, active, start);
                self.walk(ev, b, active, next)
            }
            D::Guard(g, a) => {
                let on = active && ev.get(self.s, *g).bool();
                self.walk(ev, a, on, start)
            }
            D::Loop(w, r, a) => {
                self.cost += 1;
                if active {
                    ev.unroll(self.s, *w, *r, |ev, x| {
                        self.cost += 1;
                        self.indices.push(x.clone());
                        self.walk(ev, a, true, start);
                        self.indices.pop();
                    });
                }
                start + leaf_count(a)
            }
        }
    }
}

fn cost_walk(s: &Schema, ev: &mut Eval, d: &D, visit: impl FnMut(Signed, u32, &[Num])) -> usize {
    let mut walk = Walk { s, indices: vec![], cost: 0, visit };
    walk.walk(ev, d, true, 0);
    walk.cost
}

/// For output matches. Only map wanted literals; query may expand
/// to far more.
pub fn back_paths(s: &Schema, ev: &mut Eval, d: &D, targets: &[Signed]) -> Vec<Path> {
    if targets.is_empty() {
        return vec![];
    }
    let mut hits: HashMap<_, Option<Path>> = targets.iter().map(|t| (t, None)).collect();
    cost_walk(s, ev, d, |lit, leaf, indices| {
        if let Some(slot) = hits.get_mut(&lit) {
            slot.get_or_insert_with(|| Path { leaf, indices: indices.into() });
        }
    });
    targets.iter().map(|t| hits[t].as_ref().expect("output match").clone()).collect()
}

/// Clause offsets. Prefer first occurrence.
pub fn offsets(b: &Bridge, lot: u32, row: &Row) -> HashMap<Signed, u32> {
    let mut offsets = HashMap::with_capacity(row.lits.len());
    for (i, &l) in row.lits.iter().enumerate() {
        offsets.entry(b.decode(lot, l)).or_insert(idx(i));
    }
    offsets
}

fn flip((a, n): Signed) -> Signed {
    (a, !n)
}

/// Expansion of a single rule instance.
struct Instance {
    lot: u32,
    range: Interval,
    goal: bool,
    head: Option<Signed>,
    paths: HashMap<Signed, Path>,
    cost: usize,
}

impl Instance {
    fn expand(s: &Schema, b: &Bridge, ev: &mut Eval, id: u32) -> Self {
        let why = b.reason(id);
        let lot = why.lot;
        let rule = &s.rules[why.rule.id as usize];
        assert!(why.rule.arg.bits() <= rule.params.width(), "oversize argument: {why:?}");
        ev.set(b.lots[lot as usize], &why.rule.arg);
        assert!(rule.guard.iter().all(|&g| ev.get(s, g).bool()), "guard failed: {why:?}");
        let range = keyed(lot, ev.range(s, rule));
        let head = rule.head.as_ref().map(|h| ev.lit(s, h));
        assert!(head.is_none() || !rule.want);

        let mut paths = HashMap::new();
        let cost = cost_walk(s, ev, &rule.body, |lit, leaf, indices| {
            paths.entry(lit).or_insert_with(|| Path { leaf, indices: indices.into() });
        });
        Instance { lot, range, goal: rule.want, head, paths, cost }
    }

    fn justify(&self, b: &Bridge, row: &Row) -> Justification {
        let why = b.reason(row.id);
        assert!(
            !row.range.empty() && self.range.cap(row.range) == row.range,
            "interval {:?} not covered by {:?} of {why:?}",
            row.range,
            self.range
        );
        assert_eq!(row.goal, self.goal);
        let offsets = offsets(b, self.lot, row);

        let mut head_offset = 0;
        if let Some(h) = &self.head {
            // Try reverse first.
            if let Some(&pos) = offsets.get(h) {
                for (i, &l) in row.lits.iter().enumerate() {
                    let lit = b.decode(self.lot, l ^ 1);
                    if let Some(path) = self.paths.get(&lit) {
                        return Justification {
                            reason: row.id,
                            head_offset: pos,
                            reverse: Some(Reverse { path: path.clone(), offset: idx(i) }),
                            cost: 3, // row + head + leaf
                        };
                    }
                }
            }
            head_offset = *offsets
                .get(&flip(h.clone()))
                .unwrap_or_else(|| panic!("no backward justification nor negated head: {why:?}"));
        }
        assert!(
            self.paths.keys().all(|lit| offsets.contains_key(lit)),
            "forward missing body literal: {why:?}"
        );
        Justification {
            reason: row.id,
            head_offset,
            reverse: None,
            cost: 1 + usize::from(self.head.is_some()) + self.cost,
        }
    }
}

pub fn justify(s: &Schema, b: &Bridge, rows: &[Row]) -> Vec<Justification> {
    let mut order: Vec<_> = rows.iter().enumerate().map(|(i, r)| (r.id, idx(i))).collect();
    order.sort_unstable();

    let mut result: Vec<_> = rows.iter().map(|_| Justification::default()).collect();
    let mut ev = s.eval();
    for group in order.chunk_by(|a, b| a.0 == b.0) {
        let inst = Instance::expand(s, b, &mut ev, group[0].0);
        for &(_, i) in group {
            result[i as usize] = inst.justify(b, &rows[i as usize]);
        }
    }
    result
}
