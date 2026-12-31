//! Expression placement (a cost optimization for proof requests).
//!
//! After e.g. joining, an expression could be recomputed over the joined
//! domain, or we could transport some subcolumns already computed in a
//! parent space. The proof then uses map unfolding at the cursor(s).
//! Choose this using a simple cost model (informed by the backend cost of
//! checking a column lookup), and heuristic on an AND/OR DAG.
//!
//! Only changes placement of expressions. Independent of later column
//! optimizer; we expect bit demand to be taken into account there.
//! The graph optimizes a request (usually a filter) at a time; for reuse
//! across requests we assume previous choices for cached expressions.

use super::Space;
use crate::relational_algebra::{DHashMap, DHashSet, Node, Proof, Table, Tm, bits};
use std::{cell::RefCell, rc::Rc};

#[derive(Default)]
pub(super) struct Cache {
    val: RefCell<DHashMap<Tm, Val>>,
    routes: RefCell<DHashSet<Route>>,
}

/// An expression and proof replay. Cacheable regardless of branch of proof.
#[derive(Clone)]
struct Val {
    term: Tm,
    log: Log,
}

#[derive(Clone)]
struct Log(Option<Rc<Action>>);
struct Action {
    deps: Vec<Rc<Action>>,
    unfold: Option<(Table, Tm)>,
}

impl Log {
    fn new(deps: impl Iterator<Item = Log>, unfold: Option<(Table, Tm)>) -> Self {
        let mut deps: Vec<_> = deps.filter_map(|d| d.0).collect();
        if deps.len() <= 1 && unfold.is_none() {
            Log(deps.pop())
        } else {
            Log(Some(Rc::new(Action { deps, unfold })))
        }
    }
}

impl Action {
    fn replay(&self, p: &mut Proof, seen: &mut DHashSet<*const Action>) {
        if seen.insert(self) {
            for d in &self.deps {
                d.replay(p, seen);
            }
            if let Some((t, i)) = self.unfold {
                p.unfold(t, i);
            }
        }
    }
}

type Id = usize;
type Cost = u128;

/// Resource cost: approx fixed overhead shared for lookups into same
/// number of rows with a common index column.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct Route {
    rows: usize,
    index: Tm,
}

#[derive(Default)]
struct Graph<'a> {
    // For many sparse blocks, discount gather source cost (expect
    // amortization by backend batching those lookups).
    batches: DHashMap<*const Space, usize>,
    jobs: Vec<Job<'a>>,
    memo: DHashMap<(*const Space, Tm), Id>,
    rates: DHashMap<(*const Space, Route), Rate>,
    routes: DHashMap<(*const Space, Route), Id>,
    factor: DHashMap<(*const Space, Tm), Factor>,
}

// OR: need one alternative.
struct Job<'a> {
    s: &'a Space,
    baseline: Option<Tm>, // None for resources
    choices: Vec<Choice>,
}

// AND: need all dependencies.
struct Choice {
    how: How,
    deps: Vec<Id>,
    rate: Rate,
    route_dep: bool, // if true: last dep for route resource
}

enum How {
    Cached(Val),
    Op(Node<Id>),
    Pull(Id, Id), // source job (ancestor space), index job (local)
    Resource(Route),
}

#[derive(Default, Clone, Copy)]
struct Rate {
    base: Cost,
    per: Cost, // per needed result bit
}

#[derive(Clone, Copy)]
enum Factor {
    Closed,
    /// term literally in terms of a parent index; localized term
    Parent(usize, Tm),
    Here,
}

impl<'a> Graph<'a> {
    fn add(&mut self, s: &'a Space, term: Tm) -> Id {
        let key = (s as *const _, term);
        if let Some(&i) = self.memo.get(&key) {
            return i;
        }
        let cached = s.cache.val.borrow().get(&term).cloned();
        let choices = match cached {
            Some(v) => vec![Choice {
                how: How::Cached(v),
                deps: vec![],
                rate: Rate::default(),
                route_dep: false,
            }],
            None => self.derive(s, term),
        };
        let i = self.jobs.len();
        self.jobs.push(Job { s, baseline: Some(term), choices });
        self.memo.insert(key, i);
        i
    }

    fn derive(&mut self, s: &'a Space, term: Tm) -> Vec<Choice> {
        // Default: compute here.
        let mut deps = Vec::new();
        let op = term.node().map(|t| {
            let i = self.add(s, t);
            deps.push(i);
            i
        });
        let mut choices = vec![if let Node::Row(t, index) = term.node() {
            self.gather(s, Route { rows: t.n(), index }, How::Op(op), deps)
        } else {
            Choice {
                how: How::Op(op),
                rate: direct(s.n, term, self.discount(s)),
                deps,
                route_dep: false,
            }
        }];

        // Or jump to some ancestor.
        let mut ancestor = s;
        let mut index = Tm::index(s.n);
        let mut localized = term;
        while let Factor::Parent(edge, u) = self.factor(ancestor, localized) {
            let (parent, proj, _) = &ancestor.parents[edge];
            index = proj.row(index);
            if index == term {
                break;
            } // otherwise proper subexpression

            let src = self.add(parent, u);
            let idx = self.add(s, index);
            choices.push(self.gather(
                s,
                Route { rows: parent.n, index },
                How::Pull(src, idx),
                vec![src, idx],
            ));
            ancestor = parent;
            localized = u;
        }
        choices
    }

    /// If Parent(e,t), through this lens our term is t in the indicated
    /// parent. Such terms always use the parent variable. For ambiguous
    /// edges (identical effective proj), just try the first.
    fn factor(&mut self, s: &Space, term: Tm) -> Factor {
        let k = (s as *const _, term);
        if let Some(&f) = self.factor.get(&k) {
            return f;
        }
        let f = self.factor_uncached(s, term);
        self.factor.insert(k, f);
        f
    }

    fn factor_uncached(&mut self, s: &Space, term: Tm) -> Factor {
        let op = term.node();
        if matches!(op, Node::Var(..)) {
            return Factor::Here;
        }
        if let Node::Row(t, i) = op
            && i == Tm::index(s.n)
        {
            for (e, (a, p, _)) in s.parents.iter().enumerate() {
                if *p == t {
                    return Factor::Parent(e, Tm::index(a.n));
                }
            }
            return Factor::Here;
        }
        let mut edge = None;
        let Ok(new) = op.try_map(|u| -> Result<_, ()> {
            match self.factor(s, u) {
                Factor::Here => Err(()),
                Factor::Closed => Ok(u),
                Factor::Parent(e, v) if *edge.get_or_insert(e) == e => Ok(v),
                _ => Err(()),
            }
        }) else {
            return Factor::Here;
        };
        edge.map_or(Factor::Closed, |e| Factor::Parent(e, new.tm()))
    }

    fn gather(&mut self, s: &'a Space, r: Route, how: How, mut deps: Vec<Id>) -> Choice {
        let cache_key = (s as *const _, r);
        let Rate { base, per } = if let Some(&rate) = self.rates.get(&cache_key) {
            rate
        } else {
            let rate = self.gather_cost(s, r);
            self.rates.insert(cache_key, rate);
            rate
        };
        let charge = base > 0 && !s.cache.routes.borrow().contains(&r);
        if charge {
            let rid = self.routes.entry((s, r)).or_insert_with(|| {
                let i = self.jobs.len();
                let charge = Choice {
                    how: How::Resource(r),
                    rate: Rate { base, per: 0 },
                    deps: vec![],
                    route_dep: false,
                };
                self.jobs.push(Job { s, baseline: None, choices: vec![charge] });
                i
            });
            deps.push(*rid);
        }
        Choice { how, deps, route_dep: charge, rate: Rate { base: 0, per } }
    }

    fn discount(&self, s: &Space) -> Cost {
        self.batches.get(&(s as *const _)).copied().unwrap_or(1) as Cost
    }

    fn gather_cost(&mut self, s: &'a Space, r: Route) -> Rate {
        let mut space = s;
        let mut index = r.index;
        let mut cheap = true;
        let mut depth = 0;
        while let Factor::Parent(e, t) = self.factor(space, index) {
            cheap &= space.parents[e].2;
            index = t;
            depth += 1;
            space = &space.parents[e].0;
        }

        while let Node::Extract(0, len, x) = index.node()
            && len >= bits(space.n.saturating_sub(1))
        {
            index = x;
        }

        let n = s.n as Cost;
        let m = r.rows as Cost / self.discount(s);
        let zero = Rate { base: 20_000, per: n };
        if index == Tm::index(space.n) {
            if depth == 0 {
                return zero;
            }
            if cheap {
                return Rate { base: 2_000_000 + 500 * n + 100 * m, per: 40 * n + 12 * m };
            }
        }
        random(n, m)
    }
}

// Rough relative costs (centi bits of disk budget, weighting CPU too).
// Assume gather reuse for large tables and for shared routing.
fn random(n: Cost, m: Cost) -> Rate {
    Rate { base: 2_000_000 + 3000 * n + 200 * m, per: 100 * n + 12 * m }
}

fn direct(rows: usize, term: Tm, discount: Cost) -> Rate {
    let n = rows as Cost;
    let w = term.w() as Cost;
    match term.node() {
        Node::Rank(t, _) => {
            let g = random(n, t.n() as Cost / discount);
            Rate { base: g.base + g.per * 2 * (t.w() as Cost), per: 100 * n }
        }
        Node::Eq(x, _) | Node::Ult(x, _) => Rate { base: 50_000 + (x.w() as Cost) * n * 3, per: 0 },
        Node::Mul(..) | Node::Udiv(..) | Node::Umod(..) => {
            Rate { base: 500_000 * w, per: (20 * w) * n }
        }
        Node::Add(..) | Node::Sub(..) | Node::Shl(..) | Node::Lshr(..) => {
            Rate { base: 200_000, per: 15 * n }
        }
        Node::Var(..) | Node::Extract(..) | Node::App(..) => Rate::default(),
        _ => Rate { base: 30_000, per: 4 * n },
    }
}

// Needed bit interval [lo,hi). Approximate (convex hull).
#[derive(Default, Clone, Copy)]
struct Need {
    lo: usize,
    hi: usize,
}

impl Need {
    fn add(&mut self, r: Self) {
        if r.lo >= r.hi {
            return;
        }
        if self.lo >= self.hi {
            *self = r;
        } else {
            self.lo = self.lo.min(r.lo);
            self.hi = self.hi.max(r.hi);
        }
    }

    fn cost(self, c: &Choice) -> Cost {
        if self.lo >= self.hi {
            return 0;
        }
        c.rate.base + (self.hi - self.lo) as Cost * c.rate.per
    }
}

impl Graph<'_> {
    fn width(&self, i: Id) -> usize {
        self.jobs[i].baseline.map_or(1, Tm::w)
    }
    fn all(&self, i: Id) -> Need {
        Need { lo: 0, hi: self.width(i) }
    }

    fn needs(&mut self, roots: &[Id]) -> Vec<Need> {
        let mut need = vec![Need::default(); self.jobs.len()];
        for &i in roots {
            need[i] = self.all(i);
        }
        for i in (0..need.len()).rev() {
            let r = need[i];
            if r.lo >= r.hi {
                for c in &mut self.jobs[i].choices {
                    if c.route_dep {
                        c.deps.pop();
                        c.route_dep = false;
                    }
                }
                continue;
            }
            for c in &self.jobs[i].choices {
                match c.how {
                    How::Op(Node::App(h, l)) => {
                        let w = self.width(l);
                        need[l].add(Need { lo: r.lo, hi: r.hi.min(w) });
                        need[h]
                            .add(Need { lo: r.lo.saturating_sub(w), hi: r.hi.saturating_sub(w) });
                    }
                    How::Op(Node::Extract(s, _, x)) => {
                        need[x].add(Need {
                            lo: r.lo.saturating_add(s),
                            hi: r.hi.saturating_add(s).min(self.width(x)),
                        });
                    }
                    How::Pull(src, _) => {
                        need[src].add(r);
                        for &d in &c.deps[1..] {
                            need[d] = self.all(d);
                        }
                    }
                    _ => {
                        for &d in &c.deps {
                            need[d] = self.all(d);
                        }
                    }
                }
            }
        }
        need
    }

    /// Price each use by estimated shared fanout. Iterate, keep best.
    fn choose(&mut self, roots: &[Id]) -> Vec<Option<usize>> {
        let need = self.needs(roots);
        let n = self.jobs.len();

        const K: Cost = 256;
        let mut fan = vec![0 as Cost; n];
        for job in &self.jobs {
            for c in &job.choices {
                for &d in &c.deps {
                    fan[d] += K;
                }
            }
        }
        for &r in roots {
            fan[r] += K;
        }

        let mut pick = vec![0usize; n];
        let mut best = vec![None; n];
        let mut price = vec![0 as Cost; n];
        let mut min = None;
        for step in 0..16 {
            // First round: baseline (unchanged except cached choices).
            if step != 0 {
                for (i, j) in self.jobs.iter().enumerate() {
                    let (sum, k) = j
                        .choices
                        .iter()
                        .enumerate()
                        .map(|(k, c)| {
                            let total = c
                                .deps
                                .iter()
                                .fold(need[i].cost(c), |acc, &d| acc.saturating_add(price[d]));
                            (total, k)
                        })
                        .min()
                        .unwrap();
                    pick[i] = k;
                    price[i] = sum.saturating_mul(K) / fan[i].max(K);
                }
            }

            let mut total = 0;
            let mut uses = vec![0 as Cost; n];
            for &r in roots {
                uses[r] += K;
            }
            for i in (0..n).rev() {
                if uses[i] > 0 {
                    let c = &self.jobs[i].choices[pick[i]];
                    total += need[i].cost(c);
                    for &d in &c.deps {
                        uses[d] += K;
                    }
                }
            }
            if min.is_none_or(|v| total < v) {
                min = Some(total);
                for i in 0..n {
                    best[i] = (uses[i] > 0).then_some(pick[i]);
                }
            }
            if step != 0 {
                let mut same = true;
                for i in 0..n {
                    let f = (fan[i] + uses[i].max(K)) / 2;
                    same &= fan[i] == f;
                    fan[i] = f;
                }
                if same {
                    break;
                }
            }
        }
        best
    }

    fn optimize(&mut self, roots: &[Id]) -> Vec<Val> {
        let pick = self.choose(roots);
        let mut out = vec![None::<Val>; pick.len()];
        for (i, k) in pick.into_iter().enumerate() {
            let Some(k) = k else { continue };
            let j = &self.jobs[i];
            let c = &j.choices[k];
            let e = |i: Id| out[i].as_ref().unwrap().term;
            let (term, replay) = match &c.how {
                How::Cached(v) => {
                    out[i] = Some(v.clone());
                    continue;
                }
                How::Op(node) => (node.clone().map(e).tm(), None),
                How::Pull(src, idx) => {
                    let s = self.jobs[*src].s;
                    let t = Table::map(s.n, e(*src));
                    (t.row(e(*idx)), Some((t, s.i)))
                }
                How::Resource(r) => {
                    j.s.cache.routes.borrow_mut().insert(*r);
                    continue;
                }
            };
            let logs = c.deps.iter().filter_map(|&d| out[d].as_ref().map(|v| v.log.clone()));
            let v = Val { term, log: Log::new(logs, replay) };
            j.s.cache.val.borrow_mut().insert(j.baseline.unwrap(), v.clone());
            out[i] = Some(v);
        }
        roots.iter().map(|&i| out[i].clone().unwrap()).collect()
    }
}

pub(super) fn optimize(p: &mut Proof, s: &Space, unary: &[Tm]) -> Vec<Tm> {
    let mut g = Graph::default();
    let roots: Vec<_> = unary.iter().map(|&t| g.add(s, t)).collect();
    let vals = g.optimize(&roots);

    // Every jump generated a lookup. At cursors, unfold its table;
    // the remaining identities are congruences.
    let mut seen = DHashSet::default();
    let mut at = Tm::subst_fn(|_| s.i);
    for (&base, v) in unary.iter().zip(&vals) {
        if v.term != base {
            if let Some(a) = &v.log.0 {
                a.replay(p, &mut seen);
            }
            assert!(p.equal(at(v.term), at(base)));
        }
    }
    vals.into_iter().map(|v| v.term).collect()
}

/// Prepare a joint placement for sparse blocks; optimizing those terms
/// later will return cache hits.
pub(super) fn prepare(blocks: &[(&Space, Tm)]) {
    let mut g = Graph::default();
    for &(s, _) in blocks {
        g.batches.insert(s, blocks.len());
    }
    let roots: Vec<_> = blocks.iter().map(|&(s, t)| g.add(s, t)).collect();
    g.optimize(&roots);
}
