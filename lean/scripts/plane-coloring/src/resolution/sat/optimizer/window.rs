//! Replay with local UP proof optimization.
//!
//! Process in batches of similarly-prioritized lemmas with a common
//! required scope. For each lemma, we have the previous proof as a
//! fallback (under adjusted earlier lemmas). Gather a window of earlier
//! lemmas over relevant atoms. Optionally use BCP for discovery: probe the
//! negation of the clause, to find relevant lemmas and atoms. Restrict BCP
//! to the local batch neighborhood for efficiency.
//!
//! Seek a cheap proof by unit resolution (see Local). This may also adjust
//! the clause, usually strengthening it, or possibly introducing extra
//! literals if provably already provisioned everywhere we need the lemma.
//! Prices are heuristic: they take into account width but also amortize (a
//! fraction of) a lemma's own proof price over uses, so bypassing an
//! expensive single-use lemma is highly incentivized.

use crate::sat::optimizer::{build::Build, context::*, db::*, local::Local, oracle::Oracle};

/// Probe batches have a target (not strict) size in proof steps.
/// Even within batches skip BCP on tiny proofs.
pub const DEFAULT_BATCH: usize = 120_000;
const MIN_PROBE: usize = 16;

/// Topological order. Scope sweep; wide scopes ahead of subscopes.
/// Within scope, schedule cheaply provable clauses first: minimize
/// critical-path sum of hinted literals.
fn schedule(d: &Db) -> Vec<Id> {
    let mut level = vec![0u64; d.n()];
    let mut keys = Vec::with_capacity(d.n());
    for i in d.ids() {
        let (mut prev, mut cost) = (0, 0);
        for &(j, _) in d.proof(i) {
            prev = prev.max(level[j as usize]);
            cost += u64::from(d.width(j));
        }
        let k = if d.proof(i).is_empty() { 0 } else { prev + cost.max(1) };
        level[i as usize] = k;
        keys.push((d.scope(i).lo, !d.scope(i).hi, k, i));
    }
    keys.sort_unstable();
    keys.into_iter().map(|x| x.3).collect()
}

fn var(l: Lit) -> usize {
    (l >> 1) as usize
}

#[derive(Clone, Copy)]
struct Entry {
    hi: u32,
    other: Lit,
    id: Id,
}

/// Window candidate index. One anchor (low-frequency variable) per
/// clause, plus "other" low-frequency literal as a quick filter.
struct Index {
    freq: Vec<u32>,
    lists: Vec<Vec<Entry>>,
    empty: Option<Entry>,
    price: Vec<u32>,
    seen: Vec<Id>,
}

impl Index {
    fn new(old: &Db) -> Self {
        // Frequency: proofs mentioning this variable.
        let nv = old.nl() / 2;
        let mut freq = vec![0; nv];
        for i in old.ids() {
            if old.proof(i).is_empty() {
                continue;
            }
            for &l in old.lits(i) {
                freq[var(l)] += 1;
            }
            for &(_, p) in old.proof(i) {
                if p != NONE {
                    freq[var(p)] += 1;
                }
            }
        }
        Self { freq, lists: vec![vec![]; nv], empty: None, price: vec![], seen: vec![] }
    }

    fn cost(&self, steps: &[Step]) -> u128 {
        steps.iter().map(|&(j, _)| self.price[j as usize] as u128).sum()
    }

    /// Index clauses added since last call (zero or more).
    fn sync(&mut self, d: &Db, est_uses: u32) {
        while self.price.len() < d.n() {
            let i = id(self.price.len());

            // Charge width. Also amortize half the estimated clause cost
            // over uses.
            let base = u128::from(d.width(i).max(1));
            let cost = if d.kind(i).input() { 12 * base } else { 2 * base + self.cost(d.proof(i)) };
            let price = base + cost / 2 / u128::from(est_uses.max(1));
            self.price.push(u32::try_from(price).unwrap_or(u32::MAX));
            self.seen.push(NONE);

            let c = d.lits(i);
            let hi = d.scope(i).hi;
            if c.is_empty() {
                if !d.kind(i).goal() && self.empty.is_none_or(|e| e.hi < hi) {
                    self.empty = Some(Entry { hi, other: NONE, id: i });
                }
            } else if tautology(c).is_none() {
                let score = |&l: &Lit| self.freq[var(l)];
                let anchor = c.iter().copied().min_by_key(score).unwrap();
                let rest = c.iter().copied().filter(|&l| l != anchor);
                let other = rest.min_by_key(score).unwrap_or(anchor);
                self.lists[var(anchor)].push(Entry { hi, other, id: i });
            }
        }
    }

    /// Explicitly selected candidate. Include all variables too.
    fn force(&mut self, d: &Db, w: &mut Local, stamp: Id, j: Id) {
        let k = j as usize;
        if self.seen[k] != stamp {
            self.seen[k] = stamp;
            for &l in d.lits(j) {
                w.add_var(l);
            }
            assert!(w.add(j, d.lits(j), d.kind(j).goal(), self.price[k]));
        }
    }

    /// More candidates supported on the current variables.
    /// Scope checks need only look at the right endpoint, because
    /// everything indexed had its left endpoint small enough by
    /// construction (see sweep invariant below).
    fn gather(&mut self, d: &Db, w: &mut Local, stamp: Id, scope: Range, goals: bool) {
        if let Some(e) = self.empty.filter(|e| e.hi >= scope.hi) {
            self.force(d, w, stamp, e.id);
        }

        for k in (0..w.literals.len()).step_by(2) {
            let list = &mut self.lists[var(w.literals[k])];

            // Recent candidates, dropping expired ones as we go.
            let mut read = list.len();
            let mut write = read;
            let limit = write.saturating_sub(64);
            while read > 0 && write > limit {
                read -= 1;
                let e = list[read];
                if e.hi < scope.lo {
                    continue;
                }
                write -= 1;
                list[write] = e;

                if e.hi < scope.hi || w.loc[e.other as usize] == NONE {
                    continue;
                }
                let i = e.id as usize;
                if self.seen[i] != stamp {
                    let goal = d.kind(e.id).goal();
                    if goals || !goal {
                        w.add(e.id, d.lits(e.id), goal, self.price[i]);
                    }
                }
            }
            if read < write {
                list.drain(read..write);
            }
        }
    }
}

#[derive(Default)]
struct Candidate {
    c: Vec<Lit>,
    proof: Vec<Step>,
}

struct Runner<'a> {
    old: &'a Db,
    b: Build,
    index: Index,
    oracle: Option<Oracle>,
    window: Local,
    // Reusable buffers
    weights: Vec<u32>,
    best: Candidate,
    trial: Candidate,
}

/// Rough usage estimate for oracle-generated auxiliary lemmas.
const AUX_USES: u32 = 6;

/// Sweep invariant: replacements b.id(i) for processed clauses have scopes
/// covering old.scope(i), and all auxiliary lemmas added at processing i
/// or setting up its batch have scopes covering old.scope(i) too. In
/// particular, all indexed clauses so far have left endpoint at most the
/// sweep coordinate (left endpoint of current scope).
impl Runner<'_> {
    /// Open BCP region: external dependencies of remaining batch.
    fn start_batch(&mut self, order: &[Id], budget: usize) -> usize {
        let Some(o) = &mut self.oracle else {
            return order.len();
        };
        o.clear();
        let scope = self.old.scope(order[0]);
        let mut cost = 0;
        let mut count = 0;
        for &i in order {
            if cost >= budget || self.old.scope(i) != scope {
                break;
            }
            count += 1;
            cost += self.old.proof(i).len();
            for &(p, _) in self.old.proof(i) {
                let j = self.b.new[p as usize];
                if j != NONE {
                    o.attach(&mut self.b, j);
                }
            }
        }
        self.index.sync(&self.b.d, AUX_USES);
        count
    }

    fn process(&mut self, i: Id, ctx: &Context) {
        if self.old.kind(i) != Kind::Learned {
            self.b.base(self.old, i);
            self.index.sync(&self.b.d, ctx.uses);
            return;
        }

        let Self { old, b, index, oracle, window: w, weights, best, trial } = self;

        // Replay from old assumptions over earlier replacements. The
        // one-step relaxation ensures required literals are still available.
        best.c.clear();
        best.c.extend_from_slice(old.lits(i));
        best.proof.clear();
        best.proof.extend(old.proof(i).iter().map(|&(j, p)| (b.id(j), p)));
        let mut scope = b.replay.reduce(&b.d, &mut best.c, &mut best.proof);

        // Trial assumptions: those retained in replay, plus extras.
        // If assumption literals all global, we can use goal clauses
        // for conflict, so prefer keeping to global assumptions.
        let goals = best.c.iter().all(|&l| b.d.global(l));
        w.clear();
        for (&l, &cost) in old.lits(i).iter().zip(ctx.prices.iter()) {
            weights[l as usize] = cost;
            w.add_var(l);
        }
        // Include even variables of discarded steps.
        for &(_, p) in old.proof(i) {
            if p != NONE {
                w.add_var(p);
            }
        }

        trial.c.clone_from(&best.c);
        for &l in &ctx.extras {
            if !goals || b.d.global(l) {
                weights[l as usize] = ctx.fee();
                w.add_var(l);
                trial.c.push(l);
            }
        }
        if trial.c.len() > best.c.len() {
            trial.c.sort_unstable();
        }

        // Complete search window.
        if let Some(o) = oracle {
            if best.proof.len() >= MIN_PROBE {
                let score = |l| index.freq[var(l)];
                for &j in o.probe(&b.d, i, &trial.c, &best.proof, score) {
                    index.force(&b.d, w, i, j);
                }
            }
        }
        for &(j, _) in &best.proof {
            index.force(&b.d, w, i, j);
        }
        index.gather(&b.d, w, i, old.scope(i), goals);

        // Search and choose cheaper candidate.

        let price = |l| weights[l as usize];
        if w.find(&mut trial.c, &mut trial.proof, price) {
            let s = b.replay.reduce(&b.d, &mut trial.c, &mut trial.proof);
            let cost = |x: &Candidate| {
                let lhs = x.c.iter().map(|&l| price(l) as u128).sum::<u128>();
                lhs + index.cost(&x.proof)
            };
            if cost(trial) <= cost(best) {
                scope = s;
                std::mem::swap(best, trial);
            }
        }

        let j = b.intern(scope, Kind::Learned, &best.c, &[], &best.proof);
        b.new[i as usize] = j;
        index.sync(&b.d, ctx.uses);
        if let Some(o) = oracle {
            o.attach(b, j);
            index.sync(&b.d, AUX_USES);
        }
    }
}

fn sweep(old: &Db, budget: usize) -> Build {
    let order = schedule(old);
    let contexts = contexts(old);
    let mut runner = Runner {
        old,
        b: Build::start(old),
        index: Index::new(old),
        oracle: (budget > 0).then(|| Oracle::new(old)),
        window: Local::new(old.nl()),
        weights: vec![0; old.nl()],
        best: Candidate::default(),
        trial: Candidate::default(),
    };

    let mut end = 0;
    for (k, &i) in order.iter().enumerate() {
        if k >= end && old.kind(i) == Kind::Learned {
            end = k + runner.start_batch(&order[k..], budget);
        }
        runner.process(i, &contexts[i as usize]);
    }
    runner.b
}

pub fn run(old: Db, budget: usize) -> Db {
    sweep(&old, budget).finish(old)
}
