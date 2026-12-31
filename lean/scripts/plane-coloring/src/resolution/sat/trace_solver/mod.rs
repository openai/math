// Produce reverse-unit-propagation traces for finite rule instances.

use std::io::{self, Read, Write};

type L = u32; // literal; low bit negates
type Id = u32;
const NONE: Id = !0;
const TAG: u32 = 1 << 31;
fn v(l: L) -> usize {
    (l >> 1) as usize
}

// CHECKER
#[derive(Clone, Copy)]
enum End {
    Conflict(Id),
    Goal(usize),
    Both(L),
}
mod trace;

mod kernel {
    use super::*;
    #[derive(Default)]
    pub struct Check {
        log: trace::Log,
        globals: Vec<bool>,
        goals: Vec<(L, L)>,
        arena: Vec<u32>, // repeating: (TAG | len), literals
        dead: Vec<bool>, // literal known false
        marks: Vec<u64>,
        stamp: u64,
    }

    impl Check {
        fn var(&mut self, g: bool) {
            self.log.var();
            self.globals.push(g);
            assert!(self.globals.len() <= (TAG / 2) as usize);
            self.dead.extend([false; 2]);
            self.marks.extend([0; 2]);
        }
        pub fn global(&self, l: L) -> bool {
            self.globals[v(l)]
        }
        fn goal(&mut self, h: L, w: L) {
            assert!(self.global(h) && v(w) < self.globals.len());
            self.goals.push((h, w));
        }
        fn serial(&self, i: Id) -> u32 {
            self.arena[i as usize - 1]
        }
        fn add(&mut self, c: &[L], serial: u32) -> Id {
            self.arena.push(serial);
            let i = self.arena.len();
            assert!(i < TAG as usize && c.len() < TAG as usize);
            self.arena.push(TAG + c.len() as u32);
            for &l in c {
                assert!(l < TAG);
                self.arena.push(l);
            }
            i as Id
        }
        #[inline]
        fn range(&self, i: Id) -> std::ops::Range<usize> {
            let n = self.arena[i as usize];
            assert!(n >= TAG);
            let a = i as usize + 1;
            a..a + ((n - TAG) as usize)
        }
        #[inline]
        pub fn get(&self, i: Id) -> &[L] {
            &self.arena[self.range(i)]
        }

        #[inline]
        pub fn swap(&mut self, i: Id, a: usize, b: usize) {
            let r = self.range(i);
            self.arena[r].swap(a, b);
        }
        fn marked(&self, l: L) -> bool {
            self.dead[l as usize] || self.marks[l as usize] == self.stamp
        }
        pub fn prove(&mut self, c: &[L], steps: &[(Id, L)], end: End) -> Id {
            self.stamp = self.stamp.checked_add(1).unwrap();
            for &l in c {
                self.marks[l as usize] = self.stamp;
            }
            for &(id, p) in steps.iter().rev() {
                for &l in self.get(id) {
                    assert!(l == p || self.marked(l));
                }
                self.marks[(p ^ 1) as usize] = self.stamp;
            }
            match end {
                End::Conflict(id) => assert!(self.get(id).iter().all(|&l| self.marked(l))),
                End::Both(l) => assert!(self.marked(l) && self.marked(l ^ 1)),
                End::Goal(j) => {
                    assert!(c.iter().all(|&l| self.global(l)));
                    let (h, w) = self.goals[j];
                    assert!(self.marked(h ^ 1) && self.marked(w));
                }
            }
            let arena = &self.arena;
            let serial = self.log.prove(c, steps, end, |i| arena[i as usize - 1]);
            self.add(c, serial)
        }
        pub fn unit(&mut self, id: Id, p: L) {
            self.log.unit(self.serial(id), p);
            for &l in self.get(id) {
                assert!(p == l || self.dead[l as usize]);
            }
            self.dead[(p ^ 1) as usize] = true;
        }
        pub fn goals(&self) -> &[(L, L)] {
            &self.goals
        }

        fn input(&mut self, c: &mut Vec<L>) -> Option<Id> {
            let serial = self.log.input(c);
            // remove known false and duplicates; can discard clauses freely
            self.stamp = self.stamp.checked_add(1).unwrap();
            let mut j = 0;
            for i in 0..c.len() {
                let l = c[i];
                if self.marked(l ^ 1) {
                    return None;
                }
                if !self.marked(l) {
                    self.marks[l as usize] = self.stamp;
                    c[j] = l;
                    j += 1;
                }
            }
            Some(self.add(&c[..j], serial))
        }
        pub fn compact(&mut self, keep: &mut Vec<(Id, i64)>) {
            let mut t = Vec::new();
            keep.retain_mut(|(id, _)| {
                let c = self.get(*id);
                if c.iter().any(|&l| self.dead[(l ^ 1) as usize]) {
                    return false;
                }
                t.push(self.serial(*id));
                let i = t.len();
                assert!(i < TAG as usize);
                t.push(0);
                t.extend(c.iter().copied().filter(|&l| !self.dead[l as usize]));
                t[i] = TAG + (t.len() - 1 - i) as u32;
                *id = i as Id;
                true
            });
            self.arena = t;
        }
    }

    fn lit(i: i32) -> L {
        (i.unsigned_abs() - 1) * 2 + (i < 0) as L
    }
    fn signed(l: L) -> i32 {
        (v(l) + 1) as i32 * (1 - 2 * (l & 1) as i32)
    }

    // Optional re-solve on just the inputs of the trimmed proof. We either
    // keep the old tape or replace the *whole* tape. This permits any input of
    // the run to support any output re scope intervals!
    fn finish(k: Check, s: Solver, ps: Vec<i32>, schedule: Schedule) {
        let budget =
            if schedule.rounds > 0 { (s.work() + 500).saturating_mul(200) / 100 } else { 0 };
        drop(s);
        let (globals, goals, log) = (k.globals, k.goals, k.log);
        drop((k.arena, k.dead, k.marks));
        let mut best: Option<trace::Core> = None;
        let mut cur = log.trim(&globals, &goals);
        'next: for i in 0..=schedule.rounds {
            if schedule.rounds > 0 {
                eprintln!("round {i}: {}", cur.msg);
            }
            let rerun = i < schedule.rounds && cur.outputs().any(|o| o.is_some());
            let next = rerun.then(|| setup(&cur, schedule.options, &globals, &goals, &ps));
            if best.as_ref().map_or(true, |b| cur.score < b.score) {
                best = Some(cur);
            } else {
                drop(cur);
            }

            let Some((mut k, mut s, queries)) = next else {
                break;
            };
            for query in queries {
                let Some(a) = query else {
                    k.log.no_output();
                    continue;
                };
                let left = (budget - s.work()).clamp(0, i32::MAX.into()) as i32;
                let Ok(id) = s.solve(&mut k, &a, &[left, 0, 1, 300, 4]) else {
                    eprintln!("rerun stopped");
                    break 'next;
                };
                let b = k.serial(id);
                let r = k.range(id);
                k.log.output(b, &k.arena[r]);
            }
            cur = k.log.trim(&globals, &goals);
        }
        best.unwrap().save(&globals, &goals);
    }

    fn setup(
        core: &trace::Core,
        o: Options,
        globals: &[bool],
        goals: &[(L, L)],
        ps: &[i32],
    ) -> (Check, Solver, Vec<Option<Vec<L>>>) {
        let mut used = vec![false; globals.len()];
        for (_, c) in core.inputs() {
            for &p in c {
                used[v(p)] = true;
            }
        }
        for &(p, q) in goals {
            used[v(p)] = true;
            used[v(q)] = true;
        }
        let mut k = Check::default();
        let mut s = Solver::new(o);
        for (x, &g) in globals.iter().enumerate() {
            k.var(g);
            s.var(g, if used[x] { ps[x] } else { -1 });
            s.vars[x].skip = !used[x];
        }
        for &(p, q) in goals {
            k.goal(p, q);
            s.goal();
        }
        let mut c = vec![];
        for (idx, lits) in core.inputs() {
            c.clear();
            c.extend_from_slice(lits);
            k.log.seek_input(idx);
            if let Some(id) = k.input(&mut c) {
                s.input(&mut k, id);
            }
        }
        let queries =
            core.outputs().map(|o| o.map(|c| c.iter().rev().map(|p| p ^ 1).collect())).collect();
        (k, s, queries)
    }

    pub fn ipc() {
        let (mut sin, mut sout) = (io::stdin().lock(), io::stdout().lock());
        let mut read = || {
            let mut b = [0; 4];
            sin.read_exact(&mut b).unwrap();
            i32::from_le_bytes(b)
        };
        let schedule = Schedule::options();
        let mut k = Check::default();
        let mut s = Solver::new(schedule.options);
        let mut ps = vec![];
        let mut c = Vec::new();
        // Optional sparse-formula recipe.
        let drop_mask = std::env::var_os("SAT_DROP")
            .filter(|p| !p.is_empty())
            .map(|path| std::fs::read(path).unwrap())
            .unwrap_or_default();
        let mut index = 0usize;

        loop {
            match read() {
                0 => {
                    finish(k, s, ps, schedule);
                    break;
                }
                1 => {
                    if !s.sticky {
                        s.jump(0);
                    }
                    for _ in 0..read() {
                        let g = read() != 0;
                        k.var(g);
                        let p = read();
                        ps.push(p);
                        s.var(g, p);
                    }
                    for _ in 0..read() {
                        k.goal(lit(read()), lit(read()));
                        s.goal();
                    }
                    for _ in 0..read() {
                        let i = read();
                        if i != 0 {
                            c.push(lit(i));
                        } else {
                            let skip = drop_mask
                                .get(index / 8)
                                .is_some_and(|b| (b >> (index % 8)) & 1 != 0);
                            index += 1;
                            if skip {
                                k.log.seek_input(index.try_into().unwrap());
                            } else if let Some(id) = k.input(&mut c) {
                                s.input(&mut k, id);
                            }
                            c.clear();
                        }
                    }
                    assert!(c.is_empty());
                }
                2 => {
                    let a: Vec<_> = (0..read()).map(|_| lit(read())).collect();
                    let opts: Vec<_> = (0..read()).map(|_| read()).collect();
                    let mut b = Vec::new();
                    let yes = match s.solve(&mut k, &a, &opts) {
                        Ok(id) => {
                            let a = k.serial(id);
                            let r = k.range(id);
                            k.log.output(a, &k.arena[r]);
                            for &l in k.get(id) {
                                b.extend(signed(l).to_le_bytes());
                            }
                            1i32
                        }
                        Err(bytes) => {
                            k.log.no_output();
                            b = bytes;
                            0
                        }
                    };
                    let n = i32::try_from(b.len()).unwrap();
                    sout.write_all(&yes.to_le_bytes()).unwrap();
                    sout.write_all(&n.to_le_bytes()).unwrap();
                    sout.write_all(&b).unwrap();
                    sout.flush().unwrap();
                }
                _ => panic!(),
            }
        }
    }
}

use kernel::Check;
pub(crate) fn run() {
    kernel::ipc()
}
// END CHECKER

const MAX_CONFLICTS_PER_STEP: usize = 12;
const PROJECTION_WIDTH: usize = 6;
const MAX_CUT_WIDTH: i64 = 12;

#[derive(Clone, Copy, Default)]
struct Options {
    reverse_phase: bool,
    ratio: f64,
}

struct Schedule {
    options: Options,
    rounds: usize,
}

impl Schedule {
    fn options() -> Self {
        let profile = std::env::var("SAT_PROFILE").expect("missing SAT search profile");
        let short = Options { reverse_phase: false, ratio: 1.12 };
        let directed = Options { reverse_phase: true, ratio: 1.5 };
        let (options, rounds) = match profile.as_str() {
            "directed-1" => (directed, 1),
            "short" => (short, 0),
            "directed" => (directed, 0),
            "directed-2" => (directed, 2),
            "short-4" => (short, 4),
            _ => panic!("unknown SAT search profile {profile}"),
        };
        Self { options, rounds }
    }
}

#[derive(Default)]
struct Solver {
    o: Options,
    worklist: std::collections::BinaryHeap<usize>,
    touched: Vec<usize>,
    cut: Cut,
    children: std::collections::BTreeMap<Id, Vec<Id>>,
    sticky: bool,
    vars: Vec<Var>,
    activity: Vec<(i32, f64)>,
    required: [Vec<usize>; 2],
    heap: [Vec<usize>; 2],
    cursor: [usize; 2],
    val: Vec<i8>,
    trail: Vec<L>,
    level: usize,
    trail_next: usize,
    watch: Vec<Vec<(L, Id)>>,
    keep: Vec<(Id, i64)>,
    order: Vec<usize>, // goals
    empty: Option<Id>,
    steps: Vec<(Id, L)>,
    resolvent: Vec<L>,
    inc: f64,
    slow: f64,
    fast: f64,
    tick: u32,
    conflicts: i64,
    lifts: i64,
    decisions: i64,
    props: i64,
    probes: i64,
    clean: i64,
}
#[derive(Default)]
struct Var {
    index: usize,
    refs: u32,
    skip: bool,
    level: usize,
    why: Id,
    sign: u8,
    seen: bool,
    pos: usize,
    class: usize,
    count: i32, // count within level; index by level-1
}
impl Solver {
    fn new(o: Options) -> Self {
        Solver { o, ..Self::default() }
    }
    fn var(&mut self, g: bool, p: i32) {
        self.vars.push(Var { sign: 1, pos: usize::MAX, class: g as usize, ..Var::default() });
        self.val.extend([0; 2]);
        self.watch.extend([vec![], vec![]]);
        if p == 0 {
            self.required[g as usize].push(self.vars.len() - 1);
        }
        self.activity.push((p, 0.0));
        self.lift(self.vars.len() - 1);
    }
    fn goal(&mut self) {
        self.order.push(self.order.len());
    }
    fn lift(&mut self, x: usize) {
        let h = &mut self.heap[self.vars[x].class];
        let mut i = self.vars[x].pos;
        if i == usize::MAX {
            if self.activity[x].0 < 0 {
                return;
            }
            i = h.len();
            h.push(x);
        }
        while i > 0 {
            let y = h[(i - 1) / 2];
            if self.activity[y] >= self.activity[x] {
                break;
            }
            h[i] = y;
            self.vars[y].pos = i;
            i = (i - 1) / 2;
        }
        h[i] = x;
        self.vars[x].pos = i;
    }

    fn pick(&mut self, g: usize, threshold: f64) -> Option<usize> {
        let h = &mut self.heap[g];
        while let Some(&x) = h.first() {
            if self.val[2 * x] == 0 {
                if self.activity[x] < (0, self.inc * threshold) {
                    return self.required[g].iter().copied().find(|&x| self.val[2 * x] == 0);
                }
                return Some(x);
            }
            self.vars[x].pos = usize::MAX;
            let y = h.pop().unwrap();
            if h.is_empty() {
                break;
            }
            let mut i = 0;
            while 2 * i + 1 < h.len() {
                let mut j = 2 * i + 1;
                if j + 1 < h.len() && self.activity[h[j + 1]] > self.activity[h[j]] {
                    j += 1;
                }
                let z = h[j];
                if self.activity[z] <= self.activity[y] {
                    break;
                }
                h[i] = z;
                self.vars[z].pos = i;
                i = j;
            }
            h[i] = y;
            self.vars[y].pos = i;
        }
        if threshold < 0.0 {
            while self.cursor[g] < self.vars.len() {
                let x = self.cursor[g];
                if !self.vars[x].skip && self.vars[x].class == g && self.val[2 * x] == 0 {
                    return Some(x);
                }
                self.cursor[g] += 1;
            }
        }
        None
    }
    #[inline]
    fn push(&mut self, k: &mut Check, p: L, why: Id) {
        let a = &mut self.vars[v(p)];
        a.level = self.level;
        a.index = self.trail.len();
        a.why = why;
        a.sign = (p & 1) as u8;
        self.val[p as usize] = 1;
        self.val[(p ^ 1) as usize] = -1;
        self.trail.push(p);
        if self.level == 0 {
            k.unit(why, p);
        }
    }
    fn decide(&mut self, k: &mut Check, p: L) {
        self.decisions += 1;
        self.level += 1;
        self.push(k, p, NONE);
    }
    fn choose(&mut self, k: &mut Check, x: usize) {
        let phase = self.vars[x].sign;
        let sign = if self.o.reverse_phase { 1 - phase } else { phase };
        self.decide(k, (2 * x) as L + sign as L);
    }

    fn jump(&mut self, lev: usize) {
        while let Some(&p) = self.trail.last() {
            let x = v(p);
            if self.vars[x].level <= lev {
                break;
            }
            self.val[2 * x] = 0;
            self.val[2 * x + 1] = 0;
            self.trail.pop();
            if self.vars[x].pos == usize::MAX {
                self.lift(x);
            }
            let i = &mut self.cursor[self.vars[x].class];
            *i = (*i).min(x);
        }
        self.trail_next = self.trail_next.min(self.trail.len());
        self.level = lev;
    }
    // Two watched literals; the first tuple entry is a blocking literal;
    // tag binary clauses to avoid arena access.
    fn link(w: &mut [Vec<(L, Id)>], k: &Check, id: Id) {
        let c = k.get(id);
        let h = id | if c.len() == 2 { TAG } else { 0 };
        w[(c[0] ^ 1) as usize].push((c[1], h));
        w[(c[1] ^ 1) as usize].push((c[0], h));
    }
    fn input(&mut self, k: &mut Check, id: Id) {
        let c = k.get(id);
        match c.len() {
            0 => self.empty = Some(id),
            1 => {
                let p = c[0];
                self.jump(0);
                self.push(k, p, id);
            }
            _ => {
                self.keep.push((id, i64::MAX));
                if self.level == 0 {
                    Self::link(&mut self.watch, k, id);
                    return;
                }
                let rank = |p: L| {
                    if self.val[p as usize] < 0 { self.vars[v(p)].level } else { usize::MAX }
                };
                for i in 0..2 {
                    let c = k.get(id);
                    let j = (i..c.len()).max_by_key(|&j| rank(c[j])).unwrap();
                    k.swap(id, i, j);
                }
                let p = k.get(id)[0];
                let (a, b) = (rank(p), rank(k.get(id)[1]));
                Self::link(&mut self.watch, k, id);
                if a != usize::MAX {
                    self.derive(k, End::Conflict(id));
                } else if b != usize::MAX
                    && (self.val[p as usize] == 0 || self.vars[v(p)].level > b)
                {
                    self.jump(b);
                    self.push(k, p, id);
                }
            }
        }
    }

    // Used during continuation: estimate proof cost and glue at the first UIP
    // (before projections and cut optimization). All competing conflicts are
    // in the same, possibly extended, reason trail.
    fn price(&mut self, k: &Check, mut id: Id, bound: f64) -> f64 {
        let mut levels = 0u64;
        let mut cost = 0usize;
        let val = loop {
            let c = k.get(id);
            cost += c.len();
            for &p in c {
                let x = v(p);
                let a = &mut self.vars[x];
                if a.level == 0 || a.seen {
                    continue;
                }
                a.seen = true;
                self.touched.push(x);
                if a.level == self.level {
                    self.worklist.push(a.index);
                } else {
                    cost += 4;
                    levels |= 1u64 << (a.level % 64);
                }
            }
            let val = (cost as f64).sqrt() * (1. + levels.count_ones() as f64);
            if self.worklist.len() <= 1 || val >= bound {
                break val;
            }
            id = self.vars[v(self.trail[self.worklist.pop().unwrap()])].why;
        };
        self.worklist.clear();
        for x in self.touched.drain(..) {
            self.vars[x].seen = false;
        }
        val
    }

    fn propagate(&mut self, k: &mut Check) -> Option<Id> {
        // Optionally continue briefly past the first contradiction to
        // look for another, retaining the inconsistent trail. All triggers
        // we process are at current level; the trigger of the chosen conflict
        // clause ensures its highest level, so we still leave this level.
        let mut conflicts = vec![];
        let mut limit = None;
        'scan: while self.trail_next < self.trail.len() {
            if limit.is_some_and(|t| self.props >= t) {
                break;
            }
            let p = self.trail[self.trail_next] as usize;
            self.trail_next += 1;
            self.props += 1;
            if self.watch[p].is_empty() {
                continue;
            }
            let mut w = std::mem::take(&mut self.watch[p]);
            let mut j = 0;
            for i in 0..w.len() {
                let (b, h) = w[i];
                let mut x = b;
                let mut t = self.val[b as usize];
                if t > 0 {
                    w[j] = w[i];
                    j += 1;
                    continue;
                }

                if h < TAG {
                    let c = k.get(h);
                    let f = p as L ^ 1;
                    x = c[0] ^ c[1] ^ f;
                    t = self.val[x as usize];
                    if x != b && t > 0 {
                        w[j] = (x, h);
                        j += 1;
                        continue;
                    }
                    let mut a = 2;
                    while a < c.len() && self.val[c[a] as usize] < 0 {
                        a += 1;
                    }
                    if a < c.len() {
                        self.watch[(c[a] ^ 1) as usize].push((x, h));
                        let r = (c[1] == f) as usize;
                        k.swap(h, a, r);
                        continue;
                    }
                }
                w[j] = (x, h);
                j += 1;
                let id = h & !TAG;
                if t < 0 {
                    if self.level == 0 {
                        w.drain(j..i + 1);
                        self.watch[p] = w;
                        return Some(id);
                    }
                    if conflicts.is_empty() {
                        limit = Some(self.props + 512);
                    }
                    if !conflicts.contains(&id) {
                        conflicts.push(id);
                    }
                    if conflicts.len() >= MAX_CONFLICTS_PER_STEP {
                        w.drain(j..i + 1);
                        self.watch[p] = w;
                        break 'scan;
                    }
                    continue;
                }
                self.push(k, x, id);
            }
            w.truncate(j);
            self.watch[p] = w;
        }
        if conflicts.len() <= 1 {
            return conflicts.first().copied();
        }
        let (mut best, mut clause) = (f64::INFINITY, None);
        for id in conflicts {
            let cost = self.price(k, id, best);
            if cost < best {
                best = cost;
                clause = Some(id);
            }
        }
        clause
    }
    // Multi-UIP learning. Explain falsity of literals by
    // reverse-trail traversal; optionally force globals, or decisions.
    fn mark(&mut self, x: usize) {
        let a = &mut self.vars[x];
        if a.level > 0 {
            a.refs += 1;
            if !a.seen {
                a.seen = true;
                self.worklist.push(a.index);
                let l = a.level;
                self.vars[l - 1].count += 1;
            }
        }
    }

    fn derive(&mut self, k: &mut Check, end: End) -> Id {
        let end = match end {
            End::Conflict(i) => End::Conflict(self.project(k, i)),
            _ => end,
        };
        let mut bump = true;
        self.resolvent.clear();
        self.steps.clear();
        match end {
            End::Conflict(id) => {
                for &p in k.get(id) {
                    self.mark(v(p));
                }
            }
            End::Goal(j) => {
                self.lifts += 1;
                let (h, w) = k.goals()[j];
                if self.val[h as usize] == 0 {
                    self.resolvent.push(h ^ 1);
                    bump = false;
                } else {
                    self.mark(v(h));
                }
                self.mark(v(w));
            }
            End::Both(p) => {
                self.resolvent.push(p ^ 1);
                self.mark(v(p));
                bump = false;
            }
        }
        let optimize = !matches!(end, End::Both(_));
        let mut plan = false;
        while !self.worklist.is_empty() {
            if optimize && !plan && !self.resolvent.is_empty() {
                // First literal found as usual (ensures asserting); from here
                // switch to a cut balancing clause/hint lengths.
                let price = Price {
                    k,
                    vars: &self.vars,
                    width: MAX_CUT_WIDTH,
                    global: matches!(end, End::Goal(_)),
                };
                self.cut.plan(&price, self.worklist.iter().map(|&i| v(self.trail[i])));
                plan = true;
            }
            let i = self.worklist.pop().unwrap();
            let p = self.trail[i];
            let x = v(p);
            let a = &mut self.vars[x];
            a.seen = false;
            let refs = std::mem::take(&mut a.refs) as f64;
            let (l, id) = (a.level, a.why);
            if bump {
                self.activity[x].0 = self.activity[x].0.max(0);
                self.activity[x].1 += self.inc * refs.sqrt();
                self.lift(x);
            }
            self.vars[l - 1].count -= 1;
            let stop = if plan {
                !self.cut.expand(x)
            } else {
                self.vars[l - 1].count == 0
                    && match end {
                        End::Conflict(_) => true,
                        End::Goal(_) => k.global(p),
                        End::Both(_) => id == NONE,
                    }
            };
            if stop {
                self.resolvent.push(p ^ 1);
            } else {
                let id = if plan { id } else { self.project(k, id) };
                self.vars[x].why = id;
                self.steps.push((id, p));
                for &q in k.get(id) {
                    if q != p {
                        self.mark(v(q));
                    }
                }
            }
        }
        let size = self.resolvent.len();
        let report = matches!(end, End::Both(_));
        let id = k.prove(&self.resolvent, &self.steps, end);
        if report {
            return id;
        }

        if size == 0 {
            self.empty = Some(id);
        } else {
            let mut back = 0;
            if size >= 2 {
                Self::link(&mut self.watch, k, id);
                let exp = if size <= 2 {
                    i64::MAX
                } else if size <= 5 {
                    self.conflicts + 18_000
                } else {
                    self.conflicts + 3500
                };
                self.keep.push((id, exp));
                back = self.vars[v(self.resolvent[1])].level;
            }
            self.jump(back);
            self.push(k, self.resolvent[0], id);
        }
        if bump {
            self.conflicts += 1;
            self.tick += 1;
            self.inc *= 1.025;
            if self.inc > 1e100 {
                for p in &mut self.activity {
                    p.1 *= 1e-100;
                }
                self.inc *= 1e-100;
            }
            let r = 1.0 / self.conflicts as f64;
            self.fast += (size as f64 - self.fast) * r.max(0.03);
            self.slow += (size as f64 - self.slow) * r.max(0.001);
        }
        id
    }

    fn close(&mut self, k: &mut Check) -> bool {
        if let Some(id) = self.propagate(k) {
            self.derive(k, End::Conflict(id));
            false
        } else {
            true
        }
    }
    fn work(&self) -> i64 {
        self.conflicts + self.probes + self.decisions / 128
    }
    fn reduce(&mut self, k: &mut Check) {
        // after root propagation
        for w in &mut self.watch {
            w.clear();
        }
        self.keep.retain(|t| t.1 >= self.conflicts);
        self.children.clear();
        k.compact(&mut self.keep);
        for &(id, _) in &self.keep {
            Self::link(&mut self.watch, k, id);
        }
        self.clean = self.conflicts + 8000;
    }

    fn scan(&mut self, k: &mut Check) -> bool {
        for i in 0..self.order.len() {
            let j = self.order[i];
            let (h, w) = k.goals()[j];
            if self.val[w as usize] < 0 && self.val[h as usize] >= 0 {
                if self.val[h as usize] > 0 {
                    self.order[..=i].rotate_right(1);
                }
                self.derive(k, End::Goal(j));
                return false;
            }
        }
        true
    }
    fn probe(&mut self, k: &mut Check, base: usize, w: L, r: f64, stop: i64) -> bool {
        self.probes += 1;
        if self.val[w as usize] == 0 {
            self.decide(k, w);
        }
        loop {
            if self.close(k) {
                if let Some(x) = self.pick(0, r).or_else(|| self.pick(1, r)) {
                    self.choose(k, x);
                } else {
                    return true;
                }
            } else if self.level <= base || self.empty.is_some() {
                return false;
            } else if self.work() >= stop {
                self.jump(base);
                return false;
            }
        }
    }
    fn save(&self, b: &mut Vec<u8>, opt: &[i32]) {
        if opt.is_empty() {
            for t in self.val.chunks(2) {
                b.push((t[0] + 1) as u8);
            }
        } else {
            for &x in opt {
                b.push((self.val[2 * (x as usize - 1)] + 1) as u8);
            }
        }
    }

    fn solve(&mut self, k: &mut Check, a: &[L], opt: &[i32]) -> Result<Id, Vec<u8>> {
        if self.inc == 0.0 {
            self.inc = 1.0;
        }
        let mut l = 0;
        for &p in a {
            if self.val[p as usize] > 0 {
                let t = &self.vars[v(p)];
                if t.why == NONE && t.level == l + 1 {
                    l += 1;
                }
            }
        }
        self.sticky = opt[1] < 0;
        if !self.sticky {
            self.jump(l);
        }

        let stop = if opt[0] < 0 { i64::MAX } else { self.work() + i64::from(opt[0]) };
        let mut next = self.work();
        let mut b = vec![];
        let mut done = vec![false; self.order.len()];
        'search: loop {
            if let Some(id) = self.empty {
                return Ok(id);
            }
            if !self.close(k) {
                continue;
            }
            if opt[1] > 0 && self.work() >= next {
                eprintln!(
                    "{} conf {} probes {} lifts {} dec {} prop {}",
                    self.work(),
                    self.conflicts,
                    self.probes,
                    self.lifts,
                    self.decisions,
                    self.props
                );
                next = self.work() + i64::from(opt[1]);
            }
            if self.conflicts >= self.clean {
                if self.level != 0 {
                    self.jump(0);
                    continue;
                }
                self.reduce(k);
            }
            if self.tick >= 80 && self.fast > self.slow * self.o.ratio {
                self.tick = 0;
                self.jump(0);
                continue;
            }
            for &p in a {
                if self.val[p as usize] < 0 {
                    return Ok(self.derive(k, End::Both(p)));
                }
                if self.val[p as usize] == 0 {
                    self.decide(k, p);
                    if !self.close(k) {
                        continue 'search;
                    }
                }
            }
            if self.work() >= stop {
                return Err(vec![]);
            }
            for d in 0..=opt[2] + 1 {
                let last = d == opt[2] + 1;
                let r = match d {
                    0 => opt[3] as f64 * 0.01,
                    1 => 0.,
                    _ => -1.,
                };
                while let Some(x) = self.pick(1, r) {
                    if d == 0 && !self.scan(k) {
                        continue 'search;
                    }
                    self.choose(k, x);
                    if !self.close(k) {
                        continue 'search;
                    }
                }
                if !self.scan(k) {
                    continue 'search;
                }

                let base = self.level;
                let mut n = 0;
                done.fill(false);
                if last {
                    b.clear();
                    self.save(&mut b, &opt[5..]); // base
                }
                for i in 0..self.order.len() {
                    if !last && n >= opt[4] {
                        break;
                    }
                    let j = self.order[i];
                    let (h, w) = k.goals()[j];
                    if self.val[h as usize] <= 0 || done[j] {
                        continue;
                    }
                    n += 1;
                    if !self.probe(k, base, w, r, stop) {
                        self.order[..=i].rotate_right(1);
                        continue 'search;
                    }
                    for &z in &self.order[i + 1..] {
                        done[z] |= self.val[k.goals()[z].1 as usize] > 0;
                    }
                    if last {
                        self.save(&mut b, &opt[5..]);
                    }
                    self.jump(base);
                }
            }
            return Err(b);
        }
    }
}

// A pricing heuristic for proof production. Given a set of false literals
// to explain (the sources), take a cut of their explanation DAG. We either
//   * expand a vertex: pay the length of its reason, add all its antecedents
//     of nonzero level to the set to explain; or
//   * leave it on the frontier (include as a clause literal), paying "width".
// No double charge. No expansion if no reason; can forbid leaving local
// literals. This is just min cut; we use the vertices reachable from sources
// in the final residual graph.
//
// Each var in the problem gives vertices in and out:
//   in -> out     cap width or INF     (cut: var on frontier)
//   out -> sink   cap expansion cost   (cut: var expanded)
//   out -> parent-in                   INF, for each parent not a source
// For each source's in vertex, augment until sink is unreachable and freeze
// its reachable set (outgoing cut saturated). Build the graph lazily as
// needed. Tiny flow problems here; recursive augmenting-path DFS.
//
// All of this is a heuristic; no optimality is required or checked!
const INF: i64 = 1 << 60;
const NIL: usize = usize::MAX;

#[derive(Default)]
struct Cut {
    nodes: Vec<Node>,
    edges: Vec<Edge>,
    visited: Vec<usize>,
    vars: Vec<usize>,
    index: Vec<usize>,
    source: Vec<bool>,
}
struct Node {
    head: usize, // residual edge list (both directions)
    sink: i64,   // implicit residual capacity to sink (reverse not needed)
    seen: bool,
    frozen: bool,
    make: usize, // var of out vertex, until adjacencies to parents built
}
struct Edge {
    next: usize,
    to: usize,
    cap: i64,
}
struct Price<'a> {
    k: &'a Check,
    vars: &'a [Var],
    width: i64,
    global: bool,
}

impl Node {
    fn new(sink: i64, make: usize) -> Self {
        Self { head: NIL, sink, seen: false, frozen: false, make }
    }
}

impl Cut {
    fn add(&mut self, x: usize, y: usize, c: i64) {
        let i = self.edges.len();
        self.edges.push(Edge { next: self.nodes[x].head, to: y, cap: c });
        self.edges.push(Edge { next: self.nodes[y].head, to: x, cap: 0 });
        self.nodes[x].head = i;
        self.nodes[y].head = i + 1;
    }

    fn node(&mut self, p: &Price, x: usize) -> usize {
        if self.index[x] != NIL {
            return self.index[x];
        }
        let i = self.nodes.len();
        self.index[x] = i;
        self.vars.push(x);
        let a = &p.vars[x];
        let w = if p.global && a.class == 0 { INF } else { p.width };
        let cost = if a.why == NONE { INF } else { p.k.get(a.why).len() as i64 };
        self.nodes.push(Node::new(0, NIL));
        self.nodes.push(Node::new(cost, x));
        self.add(i, i + 1, w);
        i
    }

    // Repeat DFS from a source until it sends nothing (so DFS found
    // the reach set outside already frozen vertices).
    fn dfs(&mut self, p: &Price, u: usize, limit: i64) -> i64 {
        let n = &mut self.nodes[u];
        if n.seen || n.frozen {
            return 0;
        }
        n.seen = true;
        self.visited.push(u);
        let mut sent = n.sink.min(limit);
        n.sink -= sent;
        if sent == limit {
            return sent;
        }
        let x = n.make;
        if x != NIL {
            n.make = NIL;
            for &r in p.k.get(p.vars[x].why) {
                let y = v(r);
                if y != x && p.vars[y].level > 0 && !self.source[y] {
                    let j = self.node(p, y);
                    self.add(u, j, INF);
                }
            }
        }

        let mut i = self.nodes[u].head;
        while i != NIL {
            if self.edges[i].cap > 0 {
                let got = self.dfs(p, self.edges[i].to, self.edges[i].cap.min(limit - sent));
                if got > 0 {
                    self.edges[i].cap -= got;
                    self.edges[i ^ 1].cap += got;
                    sent += got;
                    if sent == limit {
                        break;
                    }
                }
            }
            i = self.edges[i].next;
        }
        sent
    }

    fn plan(&mut self, p: &Price, roots: impl Iterator<Item = usize> + Clone) {
        for x in self.vars.drain(..) {
            self.index[x] = NIL;
            self.source[x] = false;
        }
        self.nodes.clear();
        self.edges.clear();
        self.index.resize(p.vars.len(), NIL);
        self.source.resize(p.vars.len(), false);
        for x in roots.clone() {
            self.source[x] = true;
        }
        for x in roots {
            let u = self.node(p, x);
            loop {
                let done = self.dfs(p, u, INF) == 0;
                for i in self.visited.drain(..) {
                    self.nodes[i].seen = false;
                    self.nodes[i].frozen = done;
                }
                if done {
                    break;
                }
            }
        }
    }

    fn expand(&self, x: usize) -> bool {
        self.nodes[self.index[x] + 1].frozen
    }

    // Collect frontier and proof steps for projections.
    fn collect(&mut self, p: &Price, q: L, c: &mut Vec<L>, steps: &mut Vec<(Id, L)>) {
        let x = v(q);
        if p.vars[x].level == 0 {
            return;
        }
        let n = &mut self.nodes[self.index[x] + 1];
        if n.seen {
            return;
        }
        n.seen = true;
        if self.expand(x) {
            let i = p.vars[x].why;
            for &r in p.k.get(i) {
                if r != (q ^ 1) {
                    self.collect(p, r, c, steps);
                }
            }
            steps.push((i, q ^ 1));
        } else {
            c.push(q);
        }
    }
}

impl Solver {
    // Optional tactic: if we need to use a long reason or conflict clause,
    // specialize it to the current trail. Keep its latest-assigned literal
    // (the pivot); all other literals are false. Project some of those out,
    // in favor of assumptions further back that together imply their falsity,
    // if this makes the clause substantially shorter.
    //
    // Only where pivot and at least one other literal are at the same nonzero
    // level. When projecting false literals at this level, at least one false
    // literal at the level should remain (the expansion of each propagated
    // literal has at least one parent at the level). Thus the two watches
    // both unassign on backtrack below it. For a reason clause the pivot is
    // currently true; for a conflict the pivot is false but we will backtrack.
    fn project(&mut self, k: &mut Check, mut id: Id) -> Id {
        let min = PROJECTION_WIDTH;
        if k.get(id).len() < min {
            return id;
        }
        let pivot = *k.get(id).iter().max_by_key(|&&q| self.vars[v(q)].index).unwrap();
        let idx = self.vars[v(pivot)].index;
        let level = self.vars[v(pivot)].level;

        if level == 0 || !k.get(id).iter().any(|&q| q != pivot && self.vars[v(q)].level == level) {
            return id;
        }

        'next: while k.get(id).len() >= min {
            // Try reusing a previous specialization if it currently works
            // with the same pivot, level, and strictly earlier reasons.
            if let Some(children) = self.children.get(&id) {
                'candidates: for &i in children.iter().rev() {
                    let (mut has, mut other) = (false, false);
                    for &q in k.get(i) {
                        if q == pivot {
                            has = true;
                        } else {
                            if self.val[q as usize] >= 0 || self.vars[v(q)].index >= idx {
                                continue 'candidates;
                            }
                            other |= self.vars[v(q)].level == level;
                        }
                    }
                    if has && other {
                        id = i;
                        continue 'next;
                    }
                }
            }

            // First try paying for the lower roughly-half; if this works,
            // chances of reuse are better. Then try all levels.
            let mut levels: Vec<_> = k.get(id).iter().map(|&q| self.vars[v(q)].level).collect();
            let n = (levels.len() - 1) / 2;
            let mut end = *levels.select_nth_unstable(n).1;
            loop {
                let clause = k.get(id);
                let price = Price { k, vars: &self.vars, width: 8, global: false };
                let roots = clause
                    .iter()
                    .copied()
                    .filter(|&q| q != pivot)
                    .map(v)
                    .filter(|&x| (1..=end).contains(&self.vars[x].level));
                self.cut.plan(&price, roots);
                let mut c = vec![pivot];
                let mut steps = vec![];
                for &q in clause {
                    if q != pivot {
                        if self.vars[v(q)].level > end {
                            c.push(q);
                        } else {
                            self.cut.collect(&price, q, &mut c, &mut steps);
                        }
                    }
                }

                if c.len() * 4 <= clause.len() * 3 {
                    let j = c
                        .iter()
                        .position(|&q| q != pivot && self.vars[v(q)].level == level)
                        .unwrap();
                    c.swap(1, j);
                    steps.reverse();
                    let i = k.prove(&c, &steps, End::Conflict(id));
                    Self::link(&mut self.watch, k, i);
                    self.keep.push((i, self.conflicts + 500));
                    let children = self.children.entry(id).or_default();
                    if children.len() == 16 {
                        children.remove(0);
                    }
                    children.push(i);
                    id = i;
                    continue 'next;
                }
                if end == level {
                    break 'next;
                }
                end = level;
            }
        }
        id
    }
}
