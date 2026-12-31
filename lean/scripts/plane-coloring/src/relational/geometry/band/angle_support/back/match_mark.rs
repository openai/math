//! E marker selectors.
//!
//! Unlike notes/sides, bypass Boundary service: whitelist static
//! candidates for a mark shape (compact/shapes.rs). Outsiders (missing
//! from job input) excluded directly by RWL or same Prior Sym ban mask
//! as used by serial/joint sweeps. Saves per-job intermediate
//! whitelists and shares debts across reasons.
//!
//! Heuristics for finding such Prior debts; not trusted. Take the static
//! spine rays matching the demand, intersect with death after base stamp,
//! subtract job inputs. Cache by *shape*: selector on a spine's raw rays.
//! This can identify demands in different contexts because e.g. frame turns
//! preserve quietness (needed for Zone and Blocker demands).

use super::*;
use crate::relational_algebra::Program;
use std::cell::RefCell;

pub(super) const LINK: usize = 109;
pub(super) const DEMAND: usize = 54;
pub(super) const RAY: usize = 18;

/// Keep the spine and demand except use node-marker *mask* identifier
/// in place of *node* identifier. Also one endpoint frame change when
/// relevant (node marker or blocker demand). Unused fields of a Demand
/// may be arbitrary; solver jobs use canonical padding.
pub(super) fn shape(i: &Instance, k: Tm, d: Tm) -> Tm {
    let tag = d.resize(2);
    let node_or_wish = tag.eqb(Tm::zero(2));
    let block = tag.eqb(Tm::nat(2, 1));
    let wish = d.extract(2, 1);
    let node = node_or_wish.and(wish.not());
    let r = node.and(d.extract(7, 1)).or(block.and(d.extract(32, 2).eqb(Tm::nat(2, 1))));
    let g = i.scalars["Raw.g"].at(&[k, r]);
    let g = node.or(block).mux(g, Tm::zero(g.w()));

    let mask = i.scalars["Raw.mask"].at(&[d]);

    g.app(d.extract(32, 22)).app(mask).app(d.resize(8)).app(k.resize(7))
}

pub(super) struct Matcher {
    shape: Program,
    wants: Program,
    sets: RefCell<BTreeMap<Bv, Vec<usize>>>,
}

impl Matcher {
    pub fn new(i: &Instance) -> Self {
        let k = Tm::var(LINK, 0);
        let d = Tm::var(DEMAND, 1);
        let x = Tm::var(RAY, 2);
        let shape = Program::new(&[k, d], &[shape(i, k, d)]);
        let wants = Program::new(&[k, d, x], &[i.scalars["E.wants"].at(&[k, d, x])]);
        Self { shape, wants, sets: RefCell::default() }
    }

    /// Intern shape, giving its list of static hits.
    pub fn get(&self, k: &Bv, d: &Bv, f: impl FnOnce(Bv, &[usize])) {
        let shape = self.shape.scalar(&[k.clone(), d.clone()]).pop().unwrap();
        let mut sets = self.sets.borrow_mut();
        let hits = sets.entry(shape.clone()).or_insert_with(|| {
            let sp = k.resize(7).to_usize();
            let range = &adjacency().spine[sp];
            let n = range.len();
            let ctx = Column::from_fn(LINK, n, |_| k.clone());
            let arg = Column::from_fn(DEMAND, n, |_| d.clone());
            let rays = Column::from_fn(RAY, n, |j| Bv::new(RAY, range.start + j));
            let ok = self.wants.eval(n, &[&ctx, &arg, &rays]).pop().unwrap();

            (0..n).filter(|&j| ok.word(j, 0) != 0).map(|j| range.start + j).collect()
        });
        f(shape, hits)
    }

    /// Remove Mark boundary tasks, push related Prior(Sym) debts.
    pub fn handle(&self, death: &[Stamp], sink: &mut Logs, start: usize) {
        let fresh = sink.tasks.split_off(start);
        for mut t in fresh {
            let sp = t.key.resize(7).to_usize();
            let range = &adjacency().spine[sp];
            let mut debt = vec![false; range.len()];
            t.sels.retain(|s| {
                let boundary::Sel::Mark(d) = s else {
                    return true;
                };
                self.get(&t.key, d, |_, hits| {
                    for &y in hits {
                        debt[y - range.start] = true;
                    }
                });
                false
            });
            for y in t.inputs.iter() {
                debt[y.to_usize() - range.start] = false;
            }
            let mut out = Output { sink, job: t.job, selectors: Default::default() };

            for (y, b) in range.clone().zip(debt) {
                if b && death[y] > t.base {
                    out.prior(Bv::new(RAY, y).app(&t.key), t.base, Pred::Sym);
                }
            }
            if !t.sels.is_empty() {
                sink.tasks.push(t);
            }
        }
    }
}
