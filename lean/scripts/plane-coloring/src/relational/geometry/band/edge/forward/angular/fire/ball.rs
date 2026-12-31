//! Multi-stage AC ignitions within one HN job.
//!
//! Watches maintained across stages. Proofs sliced one stage at a
//! time and with cost-sensitive AC explanation repair. Untrusted.
use super::*;

#[derive(Default)]
pub struct Step {
    pub seeds: Vec<I>,
    pub levels: Vec<Vec<(I, Need)>>,
    pub death: Option<Need>,
}

pub(in super::super) struct Fireball<'a> {
    p: Problem<'a>,
    w: Watches,
    live: Vec<bool>,
    mask: Vec<Set>,
    stack: Vec<Vec<Event>>,
}

fn del(live: &mut [bool], mask: &mut [Set], x: I) {
    live[x] = false;
    mask[x / B].del(x % B);
}

#[inline]
fn find(p: &Problem<'_>, x: I, q: I, mask: &[Set]) -> Option<I> {
    for (j, m) in p.witnesses(x, q) {
        let t = m & mask[j];
        // fast index; t is a Set with little-endian words
        for (i, b) in t.0.iter().enumerate() {
            if *b != 0 {
                return Some(j * B + i * 64 + b.trailing_zeros() as I);
            }
        }
    }
    None
}

impl<'a> Fireball<'a> {
    pub fn new(i: &Input, columns: &'a Relation) -> Self {
        let p = Problem::new(i, columns);
        let n = p.sym.len();
        let cap = n * (13 + i.need.len());
        Self {
            p,
            w: Watches { head: vec![NIL; n], pool: Vec::with_capacity(cap) },
            live: vec![true; n],
            mask: vec![Set::ONE; columns.batch.len()],
            stack: vec![],
        }
    }

    pub fn live(&self) -> &[bool] {
        &self.live
    }

    /// Do not call after retro_stage.
    pub fn stage(&mut self, seeds: &[I]) {
        let Self { p, w, live, mask, stack } = self;
        let mut ev = Vec::with_capacity(seeds.len());
        for &x in seeds {
            if live[x] {
                del(live, mask, x);
                ev.push(Event { x, ac: None });
            }
        }

        // One watch per live query, parked on any live support.
        // After deletions only watches on removed symbols may need work.
        if stack.is_empty() {
            for x in 0..live.len() {
                if live[x] {
                    for q in p.queries(x) {
                        let Some(y) = find(p, x, q, mask) else {
                            del(live, mask, x);
                            ev.push(Event { x, ac: Some(q) });
                            break;
                        };
                        let next = std::mem::replace(&mut w.head[y], small(w.pool.len()));
                        w.pool.push(Watch { x: short(x), q: short(q), next });
                    }
                }
            }
        }
        let mut i = 0;
        while i < ev.len() {
            let mut next = w.head[ev[i].x];
            i += 1;
            while next != NIL {
                let n = next;
                let a = &mut w.pool[n as I];
                next = a.next;
                let x = a.x as I;
                if !live[x] {
                    continue;
                }
                let q = a.q as I;
                if let Some(y) = find(p, x, q, mask) {
                    a.next = std::mem::replace(&mut w.head[y], n);
                } else {
                    del(live, mask, x);
                    ev.push(Event { x, ac: Some(q) });
                }
            }
        }
        stack.push(ev);
    }

    /// Explain demands among losses after this stage, assuming newly
    /// returned demands among losses before this stage. Pop the stage.
    /// With dead=true the stage must have no survivors; the explanation
    /// also shows death via a compulsory bucket.
    pub fn retro_stage(&mut self, demand: &mut [bool], dead: bool) -> Step {
        let ev = self.stack.pop().unwrap();
        let out = if dead || ev.iter().any(|e| demand[e.x]) {
            let free = self.stack.len() == 1 && self.stack[0].iter().all(|e| e.ac.is_some());
            slice(&self.p, &self.live, &ev, demand, dead, free)
        } else {
            Step::default()
        };
        for e in ev {
            self.live[e.x] = true;
        }
        out
    }
}

// One proof DAG on the symbols, active cone maintained by refcounts.
// Local search: at a symbol x in the cone, remove its reason and choose
// another one. Its inputs must have proofs avoiding x. Minimize the
// incremental cost, allowing for reuse from the active cone.
// This can often replace a seed with cheap AC.
#[derive(Clone, Copy, PartialEq)]
enum Why {
    Prior(bool),
    Seed,
    Ac(I),
    Death(I),
    Blank,
}
use Why::*;

impl Why {
    fn cost(self) -> I {
        match self {
            Prior(free) => {
                if free {
                    0
                } else {
                    15
                }
            }
            Seed => 100,
            Ac(_) => 4,
            Death(_) => 0,
            Blank => unreachable!(),
        }
    }
}

#[derive(Clone)]
struct Node {
    why: Why,
    count: I,  // refcount
    gen_no: I, // dependency check cache (per pivot)
    ok: bool,
    seen: I, // cost rank
    level: I,
}

const NONE: I = I::MAX;
struct Dag {
    nodes: Vec<Node>,
    next: I,
}

// Visit reason inputs y. Visitor can stop early with false.
fn inputs(p: &Problem<'_>, x: I, why: Why, mut f: impl FnMut(I) -> bool) -> bool {
    let mut packet = |j: I, w: Set| {
        w.0.into_iter().enumerate().all(|(i, m)| bits(m).all(|d| f(j * B + i * 64 + d)))
    };
    match why {
        Ac(q) => p.witnesses(x, q).all(|(j, w)| packet(j, w)),
        Death(q) => p.bucket[q].1.iter().all(|&(m, j)| packet(j as I, m)),
        Seed | Prior(_) => true,
        Blank => unreachable!(),
    }
}

impl Dag {
    fn serial(&mut self) -> I {
        self.next += 1;
        self.next
    }
    fn edge(&mut self, p: &Problem<'_>, x: I, add: bool) {
        let n = &mut self.nodes[x];
        let off = if add {
            n.count += 1;
            n.count > 1
        } else {
            n.count -= 1;
            n.count > 0
        };
        if !off {
            self.branch(p, x, add);
        }
    }

    fn branch(&mut self, p: &Problem<'_>, x: I, add: bool) {
        inputs(p, x, self.nodes[x].why, |y| {
            self.edge(p, y, add);
            true
        });
    }

    // Cost of adding a reason. Include edge count in score (small).
    // Also invalid on live or pivot, except stops at active children;
    // avoid() will check dependencies through those if needed.
    fn bill(&mut self, p: &Problem<'_>, x: I, why: Why, run: I, cap: &mut I) -> bool {
        if why == Blank || why.cost() >= *cap {
            return false;
        }
        *cap -= why.cost();
        inputs(p, x, why, |y| {
            if *cap <= 1 {
                return false;
            }
            *cap -= 1;
            let n = &mut self.nodes[y];
            if n.seen == run || n.count > 0 {
                return true;
            }
            n.seen = run;
            let why = n.why;
            self.bill(p, y, why, run, cap)
        })
    }

    // Dependency check: avoids pivot (currently Blank).
    fn avoid(&mut self, p: &Problem<'_>, x: I, g: I) -> bool {
        let n = &self.nodes[x];
        if n.gen_no == g {
            return n.ok;
        }
        let ok = n.why != Blank && inputs(p, x, n.why, |y| self.avoid(p, y, g));
        self.nodes[x].gen_no = g;
        self.nodes[x].ok = ok;
        ok
    }

    fn try_reason(&mut self, p: &Problem<'_>, x: I, why: Why, g: I, best: &mut (Why, I)) {
        let mut left = best.1;
        let run = self.serial();
        if self.bill(p, x, why, run, &mut left) && inputs(p, x, why, |y| self.avoid(p, y, g)) {
            *best = (why, best.1 - left);
        }
    }

    fn select(&mut self, p: &Problem<'_>, x: I, choices: impl Iterator<Item = Why>) -> bool {
        if self.nodes[x].count == 0 {
            return false;
        }
        let old = self.nodes[x].why;
        if old != Blank {
            self.branch(p, x, false);
        }
        self.nodes[x].why = Blank;
        let g = self.serial();
        let mut best = (Blank, I::MAX);
        // Try old first, dependency check unnecessary.
        if old != Blank {
            let mut cap = I::MAX;
            assert!(self.bill(p, x, old, g, &mut cap));
            best = (old, I::MAX - cap);
        }
        for why in choices {
            if why != old {
                self.try_reason(p, x, why, g, &mut best);
            }
        }
        assert!(best.0 != Blank);
        self.nodes[x].why = best.0;
        self.branch(p, x, true);
        best.0 != old
    }

    fn level(&mut self, p: &Problem<'_>, x: I) -> I {
        if self.nodes[x].level == NONE {
            let mut h = 0;
            if let why @ Ac(_) = self.nodes[x].why {
                inputs(p, x, why, |y| {
                    h = h.max(self.level(p, y));
                    true
                });
                h += 1;
            }
            self.nodes[x].level = h;
        }
        self.nodes[x].level
    }
}

fn slice(
    p: &Problem<'_>,
    live: &[bool],
    ev: &[Event],
    demand: &mut [bool],
    dead: bool,
    free: bool,
) -> Step {
    let n = live.len();
    let init = Node { why: Blank, count: 0, gen_no: 0, ok: false, seen: 0, level: NONE };
    let mut d = Dag { nodes: vec![init; n + 1], next: 0 };
    for x in 0..n {
        if !live[x] {
            d.nodes[x].why = Prior(free);
        }
    }
    for e in ev {
        d.nodes[e.x].why = e.ac.map_or(Seed, Ac);
    }
    for x in 0..n {
        if demand[x] {
            d.edge(p, x, true);
        }
    }
    let death = |d: &mut Dag| d.select(p, n, (0..12).chain(p.mark0..p.bucket.len()).map(Death));
    if dead {
        d.nodes[n].count = 1;
        death(&mut d);
    }

    if ev.iter().any(|e| e.ac.is_none()) {
        for _ in 0..2 {
            let mut change = false;
            for e in ev.iter().rev() {
                // Revise the active cone.
                let start = e.ac.is_none().then_some(Seed);
                change |= d.select(p, e.x, start.into_iter().chain(p.queries(e.x).map(Ac)));
            }
            if dead {
                change |= death(&mut d);
            }
            if !change {
                break;
            }
        }
    }

    let mut out = Step::default();
    demand.fill(false);
    for x in 0..=n {
        if d.nodes[x].count > 0 {
            match d.nodes[x].why {
                Prior(_) => demand[x] = true,
                Seed => out.seeds.push(x),
                Ac(q) => {
                    let lev = d.level(p, x);
                    while out.levels.len() < lev {
                        out.levels.push(vec![]);
                    }
                    out.levels[lev - 1].push((x, p.bucket[q].0));
                }
                Death(q) => out.death = Some(p.bucket[q].0),
                Blank => unreachable!(),
            }
        }
    }
    out
}
