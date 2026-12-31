//! Cached negative probes on deterministic projection chains.
//!
//! The full (support-only) pack for these claims uses External operations.
//! Their detector answers: if the memo's hook tree excludes this key at the
//! given proof rank using *one* already-failing condition, return Some r,
//! where r is a (possibly lower) already sufficient rank.
//!
//! Final compact claims have exact lists. Coverage of the hook expansions and
//! demand logic is not trusted. Only these lists, proved in Lean, matter.

use super::*;
use crate::relational_algebra::{Table, bits};
use std::{cell::OnceCell, collections::BTreeSet, rc::Rc};

mod cache;

pub(crate) enum Entry {
    Full(Full),
    Short(Option<Tm>), // exact list of bans; lookup or empty
}

pub(crate) struct Full {
    det: Rc<OnceCell<Detector>>,
    win: crate::relational_algebra::External,
}

impl<'a> Pack<'a> {
    /// Add an opt-in cached probe. Build may invoke deterministic
    /// projections and citations. Query through Session::memo.
    pub fn memo(
        &mut self,
        name: &str,
        pred: &str,
        priority: u32,
        build: impl Fn(&mut Session) + 'a,
    ) {
        let k = self.schema().key(pred);
        let rw = self.rank_w();
        assert!((1..64).contains(&rw));
        let base = Claim { priority, ..Claim::goal(pred, rw) };

        // Full tokens: key high, threshold low. valid if detector succeeds.
        let width = rw + k.w();

        if let Some(d) = self.prev() {
            // Keep smallest threshold per key.
            let (ks, rs) = earliest(d.sorted(name, width), k.w(), rw);
            let n = ks.len();

            if n == 0 {
                self.add(name, Claim { valid: Tm::bool(false), ..base }, |_| {});
                self.memos.insert(name.into(), Entry::Short(None));
            } else {
                let ks = Table::lit(ks);
                let ix = Tm::var(bits(n), 1);
                self.add(
                    name,
                    Claim {
                        ix_w: bits(n),
                        valid: ix.below(n),
                        rank: Table::lit(rs).row(ix),
                        guard: k.eqb(ks.row(ix)),
                        ..base
                    },
                    build,
                );
                self.memos.insert(name.into(), Entry::Short(Some(ks.rank(k))));
            }
            return;
        }

        let det = Rc::new(OnceCell::<Detector>::new());
        let win = crate::relational_algebra::External::new(width, rw + 1, {
            let det = det.clone();
            move |xs| det.get().expect("memo not sealed").cache.run(xs)
        });
        let ix = Tm::var(width, 1);
        self.add(
            name,
            Claim {
                ix_w: width,
                rank: ix.extract(0, rw),
                guard: k.eqb(ix.extract(rw, k.w())),
                valid: win.call(ix).extract(rw, 1),
                ..base
            },
            build,
        );
        {
            let det = det.clone();
            self.custom(name, move |_, _, xs| det.get().unwrap().expand(xs));
        }
        self.memos.insert(name.into(), Entry::Full(Full { det, win }));
    }

    pub(crate) fn memo_forward(&self, name: &str) -> Option<(Tm, Tm)> {
        let Entry::Full(f) = self.memos.get(name)? else { return None };
        let ix = self.problem().claim(name).ix();
        let rw = self.rank_w();
        let r = f.win.call(ix).extract(0, rw);
        Some((ix.extract(rw, ix.w() - rw).app(r), r))
    }

    pub(crate) fn finish_memos(&self) {
        let mut visiting = BTreeSet::new();
        for name in self.memos.keys() {
            self.prepare_one(name, &mut visiting);
        }
    }

    fn prepare_one(&self, name: &str, visiting: &mut BTreeSet<String>) {
        let Some(Entry::Full(f)) = self.memos.get(name) else {
            return;
        };
        if f.det.get().is_some() {
            return;
        }
        assert!(visiting.insert(name.into()), "cyclic memo: {name}");
        let b = self.build(name);
        for o in b.origins() {
            if let Origin::Claim(_, n, _) = o {
                self.prepare_one(n, visiting);
            }
        }
        f.det.set(Detector::new(self, &b)).ok().unwrap();
        visiting.remove(name);
    }
}

impl Session<'_> {
    /// Cite a memo as an opaque negative filter.
    pub fn memo(&mut self, a: Atom, name: &str) {
        let choose = match &self.pack().memos[name] {
            Entry::Full(_) => {
                let r = Tm::var(self.rank().w(), 2);
                // If strict at zero this wraps, but won't be usable.
                let t = if self.weak(self.problem().claim(name), a) {
                    r
                } else {
                    r.sub(Tm::nat(r.w(), 1))
                };
                Tm::var(a.key().w(), 0).app(t)
            }
            Entry::Short(Some(t)) => *t,
            Entry::Short(None) => return,
        };
        self.flexible(a, name, choose, None);
    }
}

fn earliest(sorted: Column, kw: usize, rw: usize) -> (Column, Column) {
    let (mut ks, mut rs) = (Column::new(kw), Column::new(rw));
    let mut prev = None;
    for x in sorted.iter() {
        let k = x.extract(rw, kw);
        if prev.as_ref() != Some(&k) {
            ks.push(&k);
            rs.push(&x.extract(0, rw));
            prev = Some(k);
        }
    }
    (ks, rs)
}

struct Detector {
    cache: cache::Winner,
    decide: crate::relational_algebra::Decision,
    dest: Vec<Option<(String, usize)>>,
}

impl Detector {
    fn expand(&self, xs: &Column) -> Vec<(String, Column)> {
        let mut rows: Vec<_> =
            self.dest.iter().map(|entry| Column::new(entry.as_ref().map_or(0, |x| x.1))).collect();
        self.decide.eval(xs.len(), &[xs], |_, result| {
            let (i, x) = result.expect("memo failure should still hold");
            if let Some(x) = x {
                rows[i].push(&x);
            }
        });
        self.dest
            .iter()
            .zip(rows)
            .filter_map(|(d, col)| {
                if col.len() == 0 { None } else { Some((d.as_ref().unwrap().0.clone(), col)) }
            })
            .collect()
    }

    /// Evaluate conjunction after substituting concrete keys. First failure
    /// suffices, so supports require at most one new demand per row.
    fn new(pack: &Pack, b: &Builder) -> Self {
        let q = b.query();
        let rw = pack.rank_w();
        let mut args: Vec<_> = b.vars().iter().map(|x| Tm::zero(x.w())).collect();
        assert!(b.vars()[2..].iter().all(|x| x.w() == 0), "memo {} has witnesses", b.name());
        args[0] = b.ix().extract(rw, b.key().w());
        args[1] = b.ix();
        let mut plug = sub(&args);

        // Skip the root constraints (incl validity!).
        let mut tests: Vec<_> = q.pos[3..].iter().map(|h| (plug(*h), None)).collect();
        let mut ids: Vec<_> = (0..q.rules.len()).collect();
        ids.sort_by_cached_key(|i| q.cfg.order.get(i).copied().unwrap_or(0));
        for i in ids {
            let hyp = plug(q.rules[i].hyp());
            if let Origin::Claim(a, n, t) = &b.origins()[i] {
                let token = plug(*t);
                let c = b.problem().claim(n);
                // On failure, smallest threshold for it:
                let rank = if let Some(Entry::Full(f)) = pack.memos.get(n) {
                    f.win.call(token).extract(0, rw)
                } else {
                    sub(&[Tm::zero(0), token])(c.rank)
                };
                let cost = if b.weak(c, *a) { rank } else { rank.add(Tm::nat(rw, 1)) };
                tests.push((hyp, Some((token, cost, n))));
            } else {
                tests.push((hyp, None));
            }
        }

        let (threshold, _) = crate::joins::quick::decision(
            &[b.ix()],
            tests.iter().map(|&(h, t)| (h, t.map(|(_, r, _)| r))),
        );
        let (decide, map) = crate::joins::quick::decision(
            &[b.ix()],
            tests.iter().map(|&(h, t)| (h, t.map(|(x, _, _)| x))),
        );
        Self {
            cache: cache::Winner::new(threshold, b.ix().w(), rw),
            decide,
            dest: map.into_iter().map(|i| tests[i].1.map(|(x, _, n)| (n.clone(), x.w()))).collect(),
        }
    }
}
