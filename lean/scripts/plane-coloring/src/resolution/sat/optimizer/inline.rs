//! Inline inexpensive lemmas. Reroot a RUP DAG at one of its assumptions
//! if the path from there to conflict can be traversed backwards.

use crate::sat::optimizer::{build::Build, db::*};

struct Reroot {
    path: Vec<u32>,
    now: u32,
    chain: Vec<Step>,
    out: Vec<Step>,
}

impl Reroot {
    fn new(nl: usize) -> Self {
        Self { path: vec![0; nl], now: 0, chain: vec![], out: vec![] }
    }

    /// Attempt to produce a direct propagation of p, replacing a hint (j,p).
    /// If p = NONE just reproduce proof j. Requires j proof goal-free.
    ///
    /// If there's only one path from p to the conflict in the original
    /// propagation DAG, do all off-path steps as before and then use the
    /// on-path clauses backwards.
    fn run<'a>(&'a mut self, d: &'a Db, j: Id, p: Lit) -> Option<&'a [Step]> {
        if p == NONE {
            return Some(d.proof(j));
        }
        if self.now == u32::MAX {
            self.path.fill(0);
            self.now = 0;
        }
        self.now += 1;
        self.out.clear();
        self.chain.clear();

        let mut tip = p;
        self.path[tip as usize] = self.now;
        for &(k, q) in d.proof(j) {
            let mut hit = false;
            for &l in d.lits(k) {
                if self.path[l as usize] == self.now {
                    if l != tip {
                        return None;
                    } // extra edge from path
                    hit = true;
                }
            }
            if !hit {
                if q == NONE {
                    return None;
                }
                self.out.push((k, q));
            } else {
                self.chain.push((k, tip));
                if q != NONE {
                    tip = q ^ 1;
                    self.path[tip as usize] = self.now;
                }
            }
        }
        self.out.extend(self.chain.iter().rev());
        Some(&self.out)
    }
}

fn select(d: &Db, rr: &mut Reroot) -> Vec<bool> {
    // Decide in reverse: when considering a lemma, its effective uses
    // after inlining later lemmas are known. These are the pivots we need
    // to be able to reroot at. Never inline goal proofs here; cap use count.
    const CAP: usize = 24;
    let mut uses: Vec<Option<Vec<Lit>>> =
        d.ids().map(|i| (d.kind(i) == Kind::Learned).then(Vec::new)).collect();
    for q in &d.queries {
        uses[q.cl as usize] = None;
    }
    let mut yes = vec![false; d.n()];
    let mut expanded = vec![];
    for i in d.ids().rev() {
        let orig = d.proof(i);
        let ok = uses[i as usize].take().is_some_and(|pivots| {
            if pivots.is_empty() {
                expanded.clear();
                return true;
            }
            if d.kind(orig.last().unwrap().0).goal() {
                return false;
            }
            // With P hinted literals and n uses of width w, cost
            // P+2w+nw -> nP (ignoring possible further overlap).
            if pivots.len() > 1 {
                let cost: u64 = orig.iter().map(|&(j, _)| d.width(j) as u64).sum();
                let n = pivots.len() as u64;
                if cost > (n + 2) * d.width(i) as u64 / (n - 1) {
                    return false;
                }
            }
            expanded.clear();
            for p in pivots {
                let Some(s) = rr.run(d, i, p) else { return false };
                expanded.extend_from_slice(s);
            }
            true
        });
        yes[i as usize] = ok;
        let deps = if ok { &expanded } else { orig };
        for &(j, p) in deps {
            if let Some(xs) = &mut uses[j as usize] {
                if xs.len() == CAP {
                    uses[j as usize] = None;
                } else {
                    xs.push(p);
                }
            }
        }
    }
    yes
}

pub fn inline(d: Db) -> Db {
    let mut rr = Reroot::new(d.nl());
    let yes = select(&d, &mut rr);
    if !yes.iter().any(|&x| x) {
        return d;
    }
    let mut b = Build::start(&d);

    let mut c = vec![];
    let mut s = vec![];
    let mut stack = vec![];
    for i in d.ids() {
        if yes[i as usize] {
            continue;
        }
        if d.kind(i) != Kind::Learned {
            b.base(&d, i);
            continue;
        }

        s.clear();
        stack.extend(d.proof(i).iter().rev().copied());
        while let Some((j, p)) = stack.pop() {
            if yes[j as usize] {
                stack.extend(rr.run(&d, j, p).unwrap().iter().rev().copied());
            } else {
                s.push((b.id(j), p));
            }
        }
        c.clear();
        c.extend_from_slice(d.lits(i));
        let j = b.emit(&mut c, &mut s);
        b.new[i as usize] = j;
    }
    b.finish(d)
}
