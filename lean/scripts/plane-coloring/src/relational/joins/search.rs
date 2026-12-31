//! Construct the plan lazily (one instruction per call).
//!
//! Currently a greedy/hand-guided left-deep strategy; knobs on `Config`.

use crate::joins::{Hint, Query, Test, cone::Cone, theory};
use crate::relational_algebra::{Tm, bits};

/// Column expression syntax uses variable i of the corresponding column width.
pub(crate) enum Filter {
    Plain(Tm, Option<Demand>),
    Dynamic(usize, Vec<Tm>),
}

impl Filter {
    pub fn test(self) -> Test {
        match self {
            Filter::Plain(t, _) => Test::Plain(t),
            Filter::Dynamic(i, args) => Test::Dynamic(i, args),
        }
    }

    pub fn costed(self, q: &Query) -> (Tm, Option<Demand>) {
        match self {
            Filter::Plain(t, d) => (t, d),
            Filter::Dynamic(i, args) => {
                let (pred, k) = q.cfg.dynamic[&i].computed(&args);
                (pred, Some((i, k)))
            }
        }
    }
}

/// Rule number, column expression computing the key demanded if used.
pub(crate) type Demand = (usize, Tm);

pub(crate) struct Join {
    /// Term to scan on the right.
    pub term: Tm,
    /// Domain {"i < n"}. Bound by theory, or entire width.
    pub n: usize,
    /// Conditions on scanned rows.
    pub checks: Vec<Tm>,
    pub key_left: Tm,
    pub key_right: Tm,
}

pub(crate) enum Step {
    /// Establish facts by equation reasoning. If no successor, branch closed
    /// by theory alone.
    Theory(theory::Log, Option<State>),
    /// Filter rows; if excluded by a test with demand, emit that demand.
    Filter(Vec<Filter>, State),
    /// Equijoin with a filtered scan (cone).
    Extend(Join, State),
    /// Partition rows by predicate; demand for each true row if specified.
    Split(Tm, Option<Demand>, State, State), // false, true
    /// One model per row; variable bindings
    Models(Vec<(Tm, Tm)>),
}

/// Planning state just before the next step.
pub(crate) struct State {
    branch: Branch,
    world: Option<Live>,
}

#[derive(Clone)]
struct Branch {
    cols: Vec<Tm>,
    hyps: Vec<Tm>,
    done_rules: Vec<bool>,
}

struct Live {
    env: theory::World,
    cone: Cone,
    checks: Vec<Tm>,
}

impl Live {
    /// For a boolean, truth value in the theory.
    fn truth(&self, t: Tm) -> Option<bool> {
        match self.env.net.words[&t].kind {
            crate::joins::cone::Kind::Const(x) => Some(x == Tm::bool(true)),
            _ => None,
        }
    }

    fn value(&self, t: Tm) -> Option<Tm> {
        self.cone.value(&self.env.net, t)
    }
}

impl Branch {
    fn restart(self) -> State {
        State { branch: self, world: None }
    }
    fn with(self, world: Live) -> State {
        State { branch: self, world: Some(world) }
    }
    fn split(self, t: Tm, mask: Tm) -> Step {
        let lo = self.clone().assuming(t.not());
        let hi = self.assuming(t);
        Step::Split(mask, None, lo.restart(), hi.restart())
    }

    fn assuming(mut self, t: Tm) -> Self {
        self.hyps.push(t);
        self
    }
}

impl State {
    pub fn new(q: &Query, cols: Vec<Tm>) -> Self {
        for t in q.hyps() {
            assert_eq!(t.w(), 1);
        }
        for &hint in &q.cfg.hints {
            match hint {
                Hint::Split(t) | Hint::If(t) => assert_eq!(t.w(), 1),
                Hint::Activate(i) => assert!(i < q.rules.len()),
                Hint::Scan(_) => {}
            }
        }
        q.validate_dynamic();
        let mut b = Branch { cols, hyps: q.pos.clone(), done_rules: vec![false; q.rules.len()] };
        for &i in &q.cfg.free {
            assert_eq!(q.rules[i].key.w(), 0);
            assert!(!q.cfg.dynamic.contains_key(&i));
            b.done_rules[i] = true;
            b.hyps.push(q.rules[i].hyp());
        }
        b.restart()
    }

    pub fn cols(&self) -> &[Tm] {
        &self.branch.cols
    }

    pub fn done(&self) -> bool {
        self.branch.done_rules.iter().all(|&b| b)
    }

    pub fn step(self, q: &Query) -> Result<Step, String> {
        let mut branch = self.branch;
        let Some(mut world) = self.world else {
            let mut roots = branch.cols.clone();
            for (i, r) in q.rules.iter().enumerate() {
                if let Some(d) = q.cfg.dynamic.get(&i) {
                    roots.extend_from_slice(&d.inputs);
                } else {
                    roots.extend([r.guard, r.key, r.effect]);
                }
            }
            for &hint in &q.cfg.hints {
                if let Hint::Split(t) | Hint::Scan(t) | Hint::If(t) = hint {
                    roots.push(t);
                }
            }
            let (log, env) = theory::build(&roots, &branch.hyps);
            return Ok(Step::Theory(
                log,
                env.map(|env| {
                    let mut checks = vec![];
                    let cone = Cone::compute(&env.net, &branch.cols, &mut checks);
                    branch.with(Live { env, cone, checks })
                }),
            ));
        };

        // Residual filters and negative occurrences of pinned rules.
        let mut discarded = false;
        let mut tests: Vec<Filter> =
            std::mem::take(&mut world.checks).into_iter().map(|c| Filter::Plain(c, None)).collect();
        for (i, r) in q.rules.iter().enumerate() {
            if branch.done_rules[i] {
                continue;
            }
            if let Some(d) = q.cfg.dynamic.get(&i) {
                if let Some(args) = d.inputs.iter().map(|&t| world.value(t)).collect() {
                    tests.push(Filter::Dynamic(i, args));
                    branch.done_rules[i] = true;
                }
            } else if world.truth(r.guard) == Some(false) || world.truth(r.effect) == Some(true) {
                branch.done_rules[i] = true;
                discarded = true;
            } else if let Some(g) = world.value(r.guard)
                && let Some(e) = world.value(r.effect)
                && let Some(k) = world.value(r.key)
            {
                tests.push(Filter::Plain(g.not().or(e), Some((i, k))));
                branch.done_rules[i] = true;
            }
        }
        if !tests.is_empty() || discarded {
            if !q.cfg.order.is_empty() {
                tests.sort_by_cached_key(|t| match t {
                    Filter::Plain(_, None) => None,
                    Filter::Plain(_, Some((i, _))) | Filter::Dynamic(i, _) => {
                        Some(*q.cfg.order.get(i).unwrap_or(&0))
                    }
                });
            }
            return Ok(Step::Filter(tests, branch.with(world)));
        }

        let vals: Option<Vec<_>> =
            world.env.vars.iter().map(|&v| world.value(v).map(|x| (v, x))).collect();
        if let Some(vals) = vals {
            return Ok(Step::Models(vals));
        }

        let max = q.cfg.max_rows;
        let mut enabled = true;
        for &hint in &q.cfg.hints {
            if let Hint::If(t) = hint {
                enabled &= world.truth(t) == Some(true);
                continue;
            }
            if !std::mem::replace(&mut enabled, true) {
                continue;
            }
            match hint {
                Hint::If(_) => unreachable!(),
                Hint::Activate(i) if q.cfg.free.contains(&i) => {
                    let r = q.rules[i];
                    if world.truth(r.guard).is_none()
                        && let Some(mask) = world.value(r.guard)
                        && world.value(r.effect).is_none()
                    {
                        return Ok(branch.split(r.guard, mask));
                    }
                }
                Hint::Activate(i) => {
                    let r = q.rules[i];
                    if !branch.done_rules[i]
                        && let Some(g) = world.value(r.guard)
                        && let Some(k) = world.value(r.key)
                    {
                        branch.done_rules[i] = true;
                        let lo = branch.clone().assuming(r.guard.not());
                        let hi = branch.assuming(r.guard).assuming(r.effect);
                        return Ok(Step::Split(g, Some((i, k)), lo.restart(), hi.restart()));
                    }
                }
                Hint::Split(t) => {
                    if world.truth(t).is_none()
                        && let Some(mask) = world.value(t)
                    {
                        return Ok(branch.split(t, mask));
                    }
                }

                Hint::Scan(t) => {
                    if world.value(t).is_none()
                        && let Some(n) = world.bound(t)
                        && n <= max
                    {
                        return Ok(world.extend(branch, t, n));
                    }
                }
            }
        }
        let Some((t, n)) = world.choose(max) else {
            return Err(format!("planner stuck: no source within {max} rows"));
        };
        Ok(world.extend(branch, t, n))
    }
}

fn full(t: Tm) -> Option<usize> {
    (t.w() < usize::BITS as usize).then(|| 1 << t.w())
}

impl Live {
    fn bound(&self, t: Tm) -> Option<usize> {
        self.env.bounds.iter().filter_map(|&(s, n)| (t == s).then_some(n)).chain(full(t)).min()
    }

    fn extend(mut self, mut branch: Branch, term: Tm, n: usize) -> Step {
        let mut checks = vec![];
        let right = Cone::compute(&self.env.net, &[term], &mut checks);
        let (key_left, key_right) = self.cone.keys(&self.env.net, &right);
        self.cone.join(&self.env.net, right, branch.cols.len(), &mut self.checks);
        branch.cols.push(term);
        let join = Join { term, n, checks, key_left, key_right };
        Step::Extend(join, branch.with(self))
    }

    /// Lightweight default strategy. Prefer explicit bounds, then
    /// variables fitting in a scan, then atom slices of variables.
    /// Within a tier: estimate a discount for overlap with the current cone.
    fn choose(&self, max: usize) -> Option<(Tm, usize)> {
        let net = &self.env.net;
        let allowed = |&(t, n): &(Tm, usize)| n <= max && self.value(t).is_none();
        let score = |&(t, n): &(Tm, usize)| {
            let mut overlap = net.generated(t);
            for (m, c) in overlap.iter_mut().zip(&self.cone.col) {
                *m &= c.is_some();
            }
            let w: usize = net.basis(&overlap).iter().map(|&a| net.atoms[a].w()).sum();
            let b = bits(n.saturating_sub(1));
            (4 * b - 3 * w.min(b), n)
        };
        let scan = |t: Tm| full(t).map(|n| (t, n));

        self.env
            .bounds
            .iter()
            .copied()
            .filter(allowed)
            .min_by_key(score)
            .or_else(|| {
                self.env.vars.iter().copied().filter_map(scan).filter(allowed).min_by_key(score)
            })
            .or_else(|| {
                self.env
                    .vars
                    .iter()
                    .flat_map(|v| net.words[v].atoms())
                    .filter_map(|a| scan(net.atoms[a]))
                    .filter(allowed)
                    .min_by_key(score)
            })
    }
}
