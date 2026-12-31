//! Maintain watched literals during unit propagation.
//!
//! Attach clauses at root (fixed scope window); probe BCP and undo.

use crate::sat::optimizer::db::*;

/// Queue/trail entries are literals assigned false.
/// When `l` is false, `reason[l]` is its clause ID or `NONE` if it was assumed.
pub struct Up {
    val: Vec<i8>,
    pub reason: Vec<Id>,
    pub trail: Vec<Lit>,

    // Implications from binary clauses.
    binary: Vec<Vec<(Lit, Id)>>,
    watch: Vec<Vec<Watch>>,
    arena: Vec<u32>,
    touched: Vec<Lit>,
}

#[derive(Clone, Copy)]
struct Watch {
    at: u32, // arena index
    // A literal of the clause; if true we can skip. (A watch
    // scanned in a probe had its list key falsified within that
    // probe; on undo the literal is unassigned again. If scanned
    // at root, its assignment stays for the batch.)
    blocker: Lit,
}

impl Up {
    pub fn new(nl: usize) -> Self {
        Self {
            val: vec![0; nl],
            reason: vec![NONE; nl],
            trail: vec![],
            binary: vec![vec![]; nl],
            watch: vec![vec![]; nl],
            arena: vec![],
            touched: vec![],
        }
    }

    pub fn clear(&mut self) {
        self.undo(0);
        self.arena.clear();
        for l in self.touched.drain(..) {
            self.binary[l as usize].clear();
            self.watch[l as usize].clear();
        }
    }

    /// Undo to previously fully propagated state.
    pub fn undo(&mut self, n: usize) {
        for l in self.trail.drain(n..) {
            self.val[l as usize] = 0;
            self.val[(l ^ 1) as usize] = 0;
        }
    }

    pub fn val(&self, l: Lit) -> i8 {
        self.val[l as usize]
    }

    pub fn push(&mut self, l: Lit, j: Id) {
        debug_assert_eq!(self.val(l), 0);
        self.val[l as usize] = -1;
        self.val[(l ^ 1) as usize] = 1;
        self.reason[l as usize] = j;
        self.trail.push(l);
    }

    /// Root must be fully propagated. Returns conflict (after which clear).
    pub fn attach(&mut self, d: &Db, j: Id) -> Option<Id> {
        let lits = d.lits(j);
        if d.kind(j).goal() || tautology(lits).is_some() {
            return None;
        }
        let start = self.arena.len();
        self.arena.push(j);
        for &l in lits {
            match self.val(l) {
                1 => {
                    self.arena.truncate(start);
                    return None;
                }
                0 => self.arena.push(l),
                _ => {}
            }
        }

        let c = &self.arena[start + 1..];
        if c.is_empty() {
            return Some(j);
        }
        let x = c[0];
        if c.len() == 1 {
            self.arena.truncate(start);
            let n = self.trail.len();
            self.push(x ^ 1, j);
            return self.run(n);
        }
        let y = c[1];
        self.touched.extend_from_slice(c);
        if c.len() == 2 {
            self.arena.truncate(start);
            self.binary[x as usize].push((y, j));
            self.binary[y as usize].push((x, j));
        } else {
            self.arena.push(NONE); // sentinel
            let at = id(start);
            self.watch[x as usize].push(Watch { at, blocker: y });
            self.watch[y as usize].push(Watch { at, blocker: x });
        }
        None
    }

    /// Propagate pending assignments from n.
    pub fn run(&mut self, mut n: usize) -> Option<Id> {
        while n < self.trail.len() {
            let l = self.trail[n];
            n += 1;
            for k in 0..self.binary[l as usize].len() {
                let (y, j) = self.binary[l as usize][k];
                let v = self.val(y);
                if v < 0 {
                    return Some(j);
                }
                if v == 0 {
                    self.push(y ^ 1, j);
                }
            }
            if !self.watch[l as usize].is_empty() {
                if let Some(j) = self.scan(l) {
                    return Some(j);
                }
            }
        }
        None
    }

    fn scan(&mut self, l: Lit) -> Option<Id> {
        let mut ws = std::mem::take(&mut self.watch[l as usize]);
        let mut keep = 0;
        'next: for k in 0..ws.len() {
            let mut w = ws[k];
            if self.val(w.blocker) <= 0 {
                let c = &mut self.arena[w.at as usize..];
                let x = c[1] ^ c[2] ^ l; // other watched literal
                w.blocker = x;
                let v = self.val[x as usize];
                if v <= 0 {
                    let mut i = 3;
                    loop {
                        let y = c[i];
                        if y == NONE {
                            // Unit or conflict.
                            let j = c[0];
                            if v < 0 {
                                ws.drain(keep..k);
                                self.watch[l as usize] = ws;
                                return Some(j);
                            }
                            self.push(x ^ 1, j);
                            break;
                        }
                        let a = self.val[y as usize];
                        if a > 0 {
                            w.blocker = y;
                            break;
                        }
                        if a == 0 {
                            c[1] = x;
                            c[2] = y;
                            c[i] = l;
                            self.watch[y as usize].push(w);
                            continue 'next;
                        }
                        i += 1;
                    }
                }
            }
            ws[keep] = w;
            keep += 1;
        }
        ws.truncate(keep);
        self.watch[l as usize] = ws;
        None
    }
}
