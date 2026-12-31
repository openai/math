//! Find inexpensive unit conflicts in a small local clause window.
//!
//! Target low heuristic total price of assumptions and rule uses. Sharing
//! propagated facts makes this a DAG cost rather than a tree cost.
//! Use a Dijkstra heuristic with one candidate per fact (literal known
//! false). When combining settled predecessors, account for their shared
//! subderivations.

use crate::sat::optimizer::db::{Id, Lit, NONE, Step, id};
use std::cmp::Reverse;
use std::collections::BinaryHeap;

type X = u32; // local literal, same negation encoding
pub type Price = u64;
const INF: Price = u64::MAX;

/// Map from database literals to local literals, with `NONE` for unmapped entries.
pub struct Local {
    pub loc: Vec<X>,
    pub literals: Vec<Lit>,

    rules: Vec<Rule>,
    args: Vec<X>,
    search: Search,
}

#[derive(Clone, Copy)]
struct Rule {
    begin: u32,
    end: u32,
    goal: bool,
    cost: u32, // finite unit cost, positive
    id: Id,
}

impl Local {
    pub fn new(nl: usize) -> Self {
        Local {
            loc: vec![NONE; nl],
            literals: vec![],
            rules: vec![],
            args: vec![],
            search: Search::default(),
        }
    }
    pub fn clear(&mut self) {
        for l in self.literals.drain(..) {
            self.loc[l as usize] = NONE;
        }
        self.rules.clear();
        self.args.clear();
    }
    pub fn add_var(&mut self, l: Lit) {
        if self.loc[l as usize] != NONE {
            return;
        }
        let i = id(self.literals.len());
        self.literals.extend([l, l ^ 1]);
        self.loc[l as usize] = i;
        self.loc[(l ^ 1) as usize] = i + 1;
    }

    /// Add rule over present variables, returning false and skipping if
    /// it would reference an absent variable.
    pub fn add(&mut self, j: Id, clause: &[Lit], goal: bool, cost: u32) -> bool {
        let start = self.args.len();
        for &l in clause {
            let x = self.loc[l as usize];
            if x == NONE {
                self.args.truncate(start);
                return false;
            }
            self.args.push(x);
        }
        self.rules.push(Rule { begin: id(start), end: id(self.args.len()), goal, cost, id: j });
        true
    }
}

#[derive(Default)]
struct Search {
    facts: Vec<Fact>,
    order: Vec<X>, // settled
    heap: BinaryHeap<Reverse<(Price, X)>>,
    best: Price,
    last: u32, // best conflict rule index

    ends: Vec<u32>,
    uses: Vec<u32>,
    state: Vec<State>,

    support: Support,
    used: Vec<bool>,
}

#[derive(Clone, Copy)]
struct Fact {
    cost: Price,
    why: u32,  // rule index or NONE assumption
    rank: u32, // index in order or NONE unsettled
}

#[derive(Clone, Copy)]
struct State {
    left: u32, // unsettled args
    xor: X,
}

/// Track supports (ancestor sets including self) by bits, indexed by
/// settlement order; get cost of combining proofs from base support plus
/// marginal bits. For large windows use narrower approximation.
#[derive(Default)]
struct Support {
    width: usize, // words
    bits: Vec<u64>,
    weights: Vec<u32>,
    tmp: Vec<u64>,
}

impl Support {
    fn clear(&mut self, nl: usize) {
        // For size > 1024 truncate to first 1024 settled nodes; the cost
        // approximation then ignores later marginal bits.
        self.width = nl.div_ceil(64).min(16);
        self.bits.clear();
        self.weights.clear();
        self.tmp.resize(self.width, 0);
    }

    fn union(&mut self, facts: &[Fact], args: &[X], skip: X) {
        let w = self.width;
        self.tmp.fill(0);
        for &x in args {
            if x == skip {
                continue;
            }
            let i = facts[x as usize].rank as usize * w;
            for (a, &b) in self.tmp.iter_mut().zip(&self.bits[i..i + w]) {
                *a |= b;
            }
        }
    }

    fn append(&mut self, facts: &[Fact], args: &[X], skip: X, cost: u32) {
        let k = self.weights.len();
        self.union(facts, args, skip);
        if k / 64 < self.width {
            self.tmp[k / 64] |= 1u64 << (k % 64);
            self.weights.push(cost);
        }
        self.bits.extend_from_slice(&self.tmp);
    }

    fn extra(&mut self, facts: &[Fact], args: &[X], skip: X, last_rank: usize) -> Price {
        self.union(facts, args, skip);
        let mut cost = 0;
        for (j, &w) in self.tmp.iter().enumerate() {
            let mut w = w & !self.bits[last_rank * self.width + j];
            while w != 0 {
                cost += Price::from(self.weights[j * 64 + w.trailing_zeros() as usize]);
                w &= w - 1;
            }
        }
        cost
    }
}

impl Rule {
    fn args(self, args: &[X]) -> &[X] {
        &args[self.begin as usize..self.end as usize]
    }
}

impl Search {
    fn offer(&mut self, x: X, cost: Price, why: u32) {
        if cost >= self.best {
            return;
        }
        let f = &mut self.facts[x as usize];
        if cost < f.cost {
            assert_eq!(f.rank, NONE);
            f.cost = cost;
            f.why = why;
            self.heap.push(Reverse((cost, x)));
        }
    }

    fn init(&mut self, rules: &[Rule], args: &[X], nl: usize) {
        self.best = INF;
        self.last = NONE;
        self.order.clear();
        self.support.clear(nl);
        self.heap.clear();
        self.facts.clear();
        self.facts.resize(nl, Fact { cost: INF, why: NONE, rank: NONE });

        // Invert incidence. After filling uses, ends[x]..ends[x+1]
        // indexes the rules mentioning x.
        self.ends.clear();
        self.ends.resize(nl + 1, 0);
        for &x in args {
            self.ends[x as usize + 1] += 1;
        }
        let mut s = 0u32;
        for count in &mut self.ends {
            let next = s + *count;
            *count = s;
            s = next;
        }
        self.uses.resize(args.len(), 0);
        self.state.clear();
        for (i, &r) in rules.iter().enumerate() {
            let mut xor = 0;
            for &x in r.args(args) {
                xor ^= x;
                self.uses[self.ends[x as usize + 1] as usize] = id(i);
                self.ends[x as usize + 1] += 1;
            }
            let left = r.end - r.begin;
            self.state.push(State { left, xor });
            let cost = Price::from(r.cost);
            if left == 0 && cost < self.best {
                self.best = cost;
                self.last = id(i);
            }
            if left == 1 && !r.goal {
                self.offer(xor ^ 1, cost, id(i));
            }
        }
    }

    /// Each time a fact becomes settled, fire rules now unit or conflicting.
    /// Consider only that unit orientation, even if eventually all arguments
    /// become settled (both literals of a variable can be reached).
    fn run(&mut self, rules: &[Rule], args: &[X]) {
        while let Some(Reverse((cost, x))) = self.heap.pop() {
            if cost >= self.best {
                break;
            }
            if cost != self.facts[x as usize].cost {
                continue;
            }
            let rank = self.order.len();
            self.order.push(x);
            self.facts[x as usize].rank = id(rank);
            let why = self.facts[x as usize].why;
            if why == NONE {
                self.support.append(&self.facts, &[], NONE, cost.try_into().unwrap());
            } else {
                let r = rules[why as usize];
                self.support.append(&self.facts, r.args(args), x ^ 1, r.cost);
            }

            for k in self.ends[x as usize]..self.ends[x as usize + 1] {
                let i = self.uses[k as usize];
                let state = &mut self.state[i as usize];
                state.left -= 1;
                state.xor ^= x;
                if state.left > 1 {
                    continue;
                }
                let unit = state.left == 1;
                let skip = if unit { state.xor } else { NONE };
                let r = rules[i as usize];
                if unit && r.goal {
                    continue;
                }
                let mut c = cost + Price::from(r.cost);
                if c >= self.best {
                    continue;
                }
                if unit && c >= self.facts[(skip ^ 1) as usize].cost {
                    continue;
                }
                // If multiple predecessors, add the cost in marginal
                // bits relative to the last predecessor x. Along a chain
                // of last-predecessor links we only add bits, so this
                // doesn't charge the same fact repeatedly.
                if r.end - r.begin > 1 + state.left {
                    c += self.support.extra(&self.facts, r.args(args), skip, rank);
                }

                if unit {
                    self.offer(skip ^ 1, c, i);
                } else if c < self.best {
                    self.best = c;
                    self.last = i;
                }
            }
        }
    }
}

impl Local {
    /// If a conflict is found, shrink assumptions and replace s with
    /// steps witnessing RUP. Must replay to reduce (esp. if both signs).
    pub fn find(
        &mut self,
        assumptions: &mut Vec<Lit>,
        s: &mut Vec<Step>,
        weight: impl Fn(Lit) -> u32,
    ) -> bool {
        let g = &mut self.search;
        g.init(&self.rules, &self.args, self.literals.len());
        for &l in &*assumptions {
            g.offer(self.loc[l as usize], Price::from(weight(l)), NONE);
        }
        g.run(&self.rules, &self.args);
        if g.last == NONE {
            return false;
        }

        g.used.clear();
        g.used.resize(self.literals.len(), false);
        let r = self.rules[g.last as usize];
        s.clear();
        s.push((r.id, NONE));
        for &x in r.args(&self.args) {
            g.used[x as usize] = true;
        }

        for &x in g.order.iter().rev() {
            if !g.used[x as usize] {
                continue;
            }
            let why = g.facts[x as usize].why;
            if why == NONE {
                continue;
            }
            let r = self.rules[why as usize];
            s.push((r.id, self.literals[x as usize] ^ 1));
            for &y in r.args(&self.args) {
                if y != x ^ 1 {
                    g.used[y as usize] = true;
                }
            }
        }
        s.reverse();
        assumptions.retain(|&l| {
            let i = self.loc[l as usize] as usize;
            g.used[i] && g.facts[i].why == NONE
        });
        true
    }
}
