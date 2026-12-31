//! Builder: dedup, RUP replay, strengthening.

use crate::sat::optimizer::db::*;
use std::collections::HashMap;

/// Candidate bucket key; collisions cost some dedup but harmless.
fn hash(c: &[Lit]) -> u64 {
    let mut h = c.len() as u64;
    for &l in c {
        h = h.rotate_left(17) ^ l as u64;
        h = h.wrapping_mul(0x9e3779b97f4a7c15);
    }
    h ^ (h >> 32)
}

/// Scratch marks for replay and trimming a proof under given assumptions.
pub struct Replay {
    now: u32,
    done: Vec<u32>,
    used: Vec<u32>,
}

impl Replay {
    pub fn new(nl: usize) -> Self {
        Self { now: 0, done: vec![0; nl], used: vec![0; nl] }
    }

    /// c is a sorted nontautology; s a forward RUP trail possibly with
    /// weakenings (i.e., a hinted clause may now just be conflicting,
    /// propagations may be repeated). Last step needed should conflict.
    /// Shrinks c to a subset and s to a strict proof.
    pub fn reduce(&mut self, d: &Db, c: &mut Vec<Lit>, s: &mut Vec<Step>) -> Range {
        if self.now == u32::MAX {
            self.done.fill(0);
            self.used.fill(0);
            self.now = 0;
        }
        self.now += 1;
        let t = self.now;
        for &l in &*c {
            self.done[l as usize] = t;
        }

        let mut n = 0;
        for i in 0..s.len() {
            let (j, p) = s[i];
            // Skip even if strengthened to conflict, because redundant.
            if p != NONE && self.done[(p ^ 1) as usize] == t {
                continue;
            }
            if p == NONE || self.done[p as usize] == t || !contains(d.lits(j), p) {
                s[n] = (j, NONE);
                n += 1;
                break;
            }
            self.done[(p ^ 1) as usize] = t;
            s[n] = (j, p);
            n += 1;
        }
        s.truncate(n);
        assert_eq!(s.last().unwrap().1, NONE);

        let mut start = n;
        let mut scope = Range::ALL;
        for i in (0..n).rev() {
            let (j, p) = s[i];
            if p == NONE || self.used[(p ^ 1) as usize] == t {
                for &l in d.lits(j) {
                    if l != p {
                        self.used[l as usize] = t;
                    }
                }
                scope = scope.intersect(d.scope(j));
                start -= 1;
                s[start] = (j, p);
            }
        }
        s.drain(..start);
        c.retain(|&l| self.used[l as usize] == t);
        scope
    }
}

fn contains(c: &[Lit], x: Lit) -> bool {
    if c.len() <= 16 { c.contains(&x) } else { c.binary_search(&x).is_ok() }
}

pub struct Build {
    pub d: Db,
    pub new: Vec<Id>,
    pub replay: Replay,
    index: HashMap<u64, Id>,
}

impl Build {
    pub fn start(old: &Db) -> Self {
        Self {
            d: Db::blank(old.ext.clone()),
            new: vec![NONE; old.n()],
            replay: Replay::new(old.nl()),
            index: HashMap::new(),
        }
    }

    /// Rename already-emitted clause reference.
    pub fn id(&self, i: Id) -> Id {
        let j = self.new[i as usize];
        assert_ne!(j, NONE);
        j
    }

    pub fn finish(mut self, mut old: Db) -> Db {
        self.d.queries = std::mem::take(&mut old.queries);
        drop(old);
        drop(self.index);
        self.d.retarget(&self.new);
        self.d.trim();
        self.d
    }

    pub fn intern(&mut self, scope: Range, kind: Kind, c: &[Lit], raw: &[Lit], s: &[Step]) -> Id {
        assert!(!scope.empty());
        let h = hash(c) ^ ((kind.goal() as u64) << 63);
        let candidate = self.index.entry(h).or_insert(NONE);
        let i = *candidate;
        if i != NONE
            && self.d.scope(i).has(scope)
            && self.d.kind(i).goal() == kind.goal()
            && self.d.lits(i) == c
        {
            return i;
        }
        let j = self.d.push(scope, kind, c, raw, s);

        // Heuristic for mostly left-to-right sweeps over scopes: keep just
        // one clause per hash, maximizing right endpoint.
        let priority = |s: Range| (s.hi, !s.lo);
        if i == NONE || priority(self.d.scope(i)) < priority(scope) {
            *candidate = j;
        }
        j
    }

    pub fn base(&mut self, old: &Db, i: Id) {
        assert_ne!(old.kind(i), Kind::Learned);
        self.new[i as usize] = self.intern(old.scope(i), old.kind(i), old.lits(i), old.raw(i), &[]);
    }

    /// Add clause justified by steps, reducing first (mutates c and s).
    /// Returns index of a possibly stronger clause in the new Db.
    pub fn emit(&mut self, c: &mut Vec<Lit>, s: &mut Vec<Step>) -> Id {
        if let Some(l) = tautology(c) {
            return self.intern(Range::ALL, Kind::Taut, &[l, l ^ 1], &[], &[]);
        }
        let scope = self.replay.reduce(&self.d, c, s);
        self.intern(scope, Kind::Learned, c, &[], s)
    }
}

/// Scope sweep. Dependencies always have superset scope, so
/// this is topological. Within scope, preserve order (locality).
fn scope_order(d: &Db) -> Vec<Id> {
    let mut order: Vec<_> = d.ids().collect();
    order.sort_by_key(|&i| {
        let r = d.scope(i);
        (r.lo, !r.hi)
    });
    order
}

/// Replay whole Db in scope order, reducing and sharing.
pub fn clean(d: Db) -> Db {
    let mut b = Build::start(&d);
    let mut c = vec![];
    let mut s = vec![];
    for i in scope_order(&d) {
        if d.kind(i) != Kind::Learned {
            b.base(&d, i);
        } else {
            c.clear();
            c.extend_from_slice(d.lits(i));
            s.clear();
            s.extend(d.proof(i).iter().map(|&(j, p)| (b.id(j), p)));
            let j = b.emit(&mut c, &mut s);
            b.new[i as usize] = j;
        }
    }
    b.finish(d)
}
