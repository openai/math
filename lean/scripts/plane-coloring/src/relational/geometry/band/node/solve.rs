//! Solver entry points.

use super::*;

/// Distinct mutable entries in increasing order.
fn chosen<'a>(vs: &'a mut [VVert], ids: impl Iterator<Item = I>) -> Vec<&'a mut VVert> {
    let mut todo = vs;
    let mut offset = 0;
    let mut out = vec![];
    for i in ids {
        let (_, tail) = todo.split_at_mut(i - offset);
        let (v, rest) = tail.split_first_mut().unwrap();
        offset = i + 1;
        todo = rest;
        out.push(v);
    }
    out
}

/// Batch parallel work. Each task gets its own clock, advances as
/// needed. Deterministic output and merging of logs.
fn batch<R: Send>(
    tasks: &mut [&mut VVert],
    file: &mut NodeData,
    clock: &mut Clock,
    f: impl Fn(&mut VVert, &[Entry], &mut Local) -> R + Sync,
) -> Vec<R> {
    let mut out = Vec::with_capacity(tasks.len());
    let start = *clock;
    for chunk in tasks.chunks_mut(2048) {
        let es = &file.entries;
        let rows = par(
            chunk,
            || (),
            |_, _, v| {
                let mut log = Local::new(start, v.ctx);
                (f(v, es, &mut log), log)
            },
        );
        for (x, log) in rows {
            out.push(x);
            log.join(clock, &mut file.trace);
        }
    }
    out
}

use std::sync::atomic::{AtomicBool, Ordering as AtomicOrder};
static LIGHT: AtomicBool = AtomicBool::new(false);

static SPARK: AtomicBool = AtomicBool::new(false);
pub(super) fn spark() -> bool {
    SPARK.load(AtomicOrder::Relaxed)
}

static LEX: AtomicBool = AtomicBool::new(false);
pub(super) fn lex() -> bool {
    LEX.load(AtomicOrder::Relaxed)
}

impl Nodes {
    /// Mode selector for future press calls (global). "0": cheap,
    /// "": regular. Optional suffix "s": check spark. Independent of checkpointed state.
    /// Optional prefix "l": conditioned lex pruning.
    pub fn control(spec: &str) {
        LEX.store(spec.starts_with('l'), AtomicOrder::Relaxed);
        let spec = spec.strip_prefix('l').unwrap_or(spec);
        SPARK.store(spec.ends_with('s'), AtomicOrder::Relaxed);
        let spec = spec.strip_suffix('s').unwrap_or(spec);
        LIGHT.store(
            match spec {
                "" => false,
                "0" => true,
                _ => panic!("unknown node mode {spec:?}"),
            },
            AtomicOrder::Relaxed,
        );
    }

    /// Lighter step omitting angular.
    pub fn cheap(&mut self, cat: &Catalog, clock: &mut Clock) {
        let mut jobs: Vec<_> = self.vs.iter_mut().filter(|v| v.live).collect();
        batch(&mut jobs, &mut self.file, clock, |v, e, log| v.press(e, cat, log, true));
    }

    /// Local refinement, including angular at crown nodes in regular mode.
    pub fn press(&mut self, cat: &Catalog, clock: &mut Clock) {
        self.press_if(cat, clock, |_| true)
    }

    pub fn press_if(&mut self, cat: &Catalog, clock: &mut Clock, want: impl Fn(&VVert) -> bool) {
        let mut jobs: Vec<_> = self.vs.iter_mut().filter(|v| v.live && want(v)).collect();
        let light = LIGHT.load(AtomicOrder::Relaxed);
        batch(&mut jobs, &mut self.file, clock, |v, e, log| v.press(e, cat, log, light));
    }

    fn add_split(&mut self, i: I, q: Query) {
        let l = self.vs.len();
        self.file.entries[i].children = Some([l, l + 1]);
        let keep = self.file.entries[i].keep;
        let mut left = self.vs[i].clone();
        self.vs[i].retire();
        left.ctx = l;
        left.cache = None;
        let mut right = left.clone();
        right.ctx = l + 1;
        let t = left.t;
        right.sym.retain(|&g| q.mask.iter().all(|p| q.mask.get(g.p(t, p))));
        for (yes, v) in [(false, left), (true, right)] {
            self.file.entries.push(Entry {
                t,
                sym: v.sym.clone(),
                parent: Some(i),
                children: None,
                birth: self.epoch,
                grp: 0,
                tin: 0,
                last: 0,
                yes,
                twice: q.twice,
                mask: q.mask,
                keep: if yes { l + 1 } else { keep },
                lane: q.lane,
                base: q.base,
            });
            self.vs.push(v);
        }
    }

    /// Split eligible live contexts, increment epoch. May cascade multiple
    /// binary levels. Return for each ID now allocated the ancestor ID
    /// before the call (self for existing contexts).
    pub fn split(
        &mut self,
        cat: &Catalog,
        clock: &mut Clock,
        top: I,
        rate: impl Fn(I, &VVert) -> u64 + Sync,
        want: impl Fn(&VVert) -> bool,
    ) -> Vec<I> {
        self.epoch += 1;
        let mut todo: Vec<_> =
            self.vs.iter().filter(|v| v.live && want(v)).map(|v| v.ctx).collect();
        let mut parent: Vec<I> = (0..self.vs.len()).collect();
        while !todo.is_empty() {
            let mut jobs = chosen(&mut self.vs, todo.drain(..));
            let qs = batch(&mut jobs, &mut self.file, clock, |v, e, log| {
                v.close(log);
                let k = v.kind();
                v.choose(e, k, cat, top, &rate).map(|q| (v.ctx, k, q))
            });
            drop(jobs);

            let s = clock.tick();
            let old = self.vs.len();
            for (i, k, q) in qs.into_iter().flatten() {
                self.file.trace.before_split(&self.vs[i], s);
                let l = self.vs.len();
                self.add_split(i, q);
                parent.push(parent[i]);
                parent.push(parent[i]);
                match k {
                    Kind::Crown => (),
                    Kind::Root => {
                        if matches!(self.vs[l].kind(), Kind::Root) {
                            todo.push(l);
                            todo.push(l + 1);
                        }
                    }
                    Kind::Bell => todo.push(l),
                }
            }
            let mut kids: Vec<_> = self.vs[old..].iter_mut().collect();
            batch(&mut kids, &mut self.file, clock, |v, e, log| v.entered(e, cat, log));
            todo.retain(|&i| self.vs[i].live);
        }
        parent
    }
}

// For scheduling
impl Nodes {
    pub fn can_d(&self) -> Vec<bool> {
        self.vs
            .iter()
            .map(|v| v.t == D && v.live && v.clone().ask(&self.file.entries, v.kind()).is_some())
            .collect()
    }
    pub fn icon_group_d(&self, v: &VVert) -> usize {
        let yes = base_yes(v, &self.file.entries);
        (0..4).filter(|&i| yes[i].is_some()).map(|i| 1 << i).sum()
    }
}
