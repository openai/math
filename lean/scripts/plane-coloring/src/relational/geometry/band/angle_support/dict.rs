//! Static catalog dictionary and coverage certification.
//!
//! Index finite angle cells and their intersections.
//!
//! Projection rule `N.catalog` for `N.Beat`: no moves, one scalar fact
//! guarded by endpoint type crown. Effect for t = tune, i = gid(t), j = rot(t):
//! i < SIZE ∧ j < 6 ∧ typ(i)=endpoint type ∧ spin(get(i),j)=t
//! ∧ (i ++ j < SIZE ++ 0). Last conjunct useful for a joint scan;
//! or scan i alone when possible. Not installed as hook by default.

use super::*;
use crate::joins::factor::{self, Engine, Step};
use crate::relational_algebra::{Bv, Column, Proof, Thm, Tm};
use crate::relational_rules::{Args, Instance, Obligation};
use std::path::Path;

pub struct AngularData;

impl BandComponent for AngularData {
    fn load(_: &Path) -> Self {
        Self
    }

    fn dictionary(&self, _: &BandData, args: &mut Args) {
        dictionary(args);
    }

    fn register<'a>(&'a self, _: &'a BandData, i: &'a Instance, r: &mut Register<'a>) {
        super::guide::register(r, i);
        r.obligation("catalogCheck", move |ob| prove(i, ob));
    }
}

/// Scalar API. Tune is packed 72-bit (first pipe low; each pipe 12 bits
/// with type in high 2). Global ID = per-type ID + type offset.
#[derive(Clone, Copy)]
pub struct TuneLib {
    gid: Tm,
    rot: Tm,
    get: Tm,
}

const OFFSET: u32 = 168237;

impl TuneLib {
    pub const SIZE: u32 = 277047;

    pub fn new(i: &Instance) -> Self {
        Self {
            gid: i.scalars["Catalog.gid"].body,
            rot: i.scalars["Catalog.rot"].body,
            get: i.scalars["Catalog.get"].body,
        }
    }

    /// Tune→global ID (20 bits), matching Ways::find for catalog tunes.
    pub fn gid(self, tune: Tm) -> Tm {
        self.gid.at(tune)
    }

    /// Tune→slot (3 bits) needed to reconstruct tune from representative,
    /// matching Ways::find for catalog tunes.
    pub fn rot(self, tune: Tm) -> Tm {
        self.rot.at(tune)
    }

    /// Global ID→representative tune.
    pub fn get(self, gid: Tm) -> Tm {
        self.get.at(gid)
    }

    fn off(ty: Tm) -> Tm {
        ty.eqb(Tm::zero(2)).mux(Tm::zero(20), Tm::nat(20, OFFSET as usize))
    }

    /// Per-type ID→global ID (both 20 bits).
    pub fn global(self, ty: Tm, id: Tm) -> Tm {
        id.add(Self::off(ty))
    }

    /// index of the global entry in the finite table
    pub fn global_nat(ty: usize, id: u32) -> u32 {
        id + [0, OFFSET][ty]
    }
}

fn dictionary(args: &mut Args) {
    let c = catalog();
    let size = TuneLib::SIZE as usize;
    let mut tunes = Column::with_capacity(72, size);

    // Mirrors Catalog.index: hash normalized tune to 35 bits (injective
    // on catalog by choice of slices); bucket on high bits, then displacement
    // places all entries without conflicts. Correctness of tables on actual
    // tunes follows from checked obligation, not this construction.
    const SLOTS: usize = 1 << 19;
    let mut buckets = vec![vec![]; 1 << 16];
    for ty in 0..2 {
        for (id, rec) in c.ways(ty).recs.iter().enumerate() {
            let gid = TuneLib::global_nat(ty, id as u32) as usize;
            assert_eq!(gid, tunes.len());
            let x = rec
                .tune
                .into_iter()
                .rev()
                .fold(0u128, |a, p| a << 12 | (ty as u128) << 10 | p as u128);
            tunes.push(&Bv::from_fn(72, |j| (x >> (64 * j)) as u64));

            let xx = x | (x << 72);
            let part = |k: usize| ((xx >> k) & ((1 << 35) - 1)) as usize;
            let h = part(48) ^ part(64) ^ part(30) ^ part(7) ^ part(35);
            buckets[h / SLOTS].push((h % SLOTS, gid));
        }
    }
    assert_eq!(tunes.len(), size);

    let mut shift = vec![0; buckets.len()];
    let mut ids = vec![None; SLOTS];
    let mut order: Vec<_> = (0..buckets.len()).collect();
    order.sort_by_key(|&i| std::cmp::Reverse(buckets[i].len()));
    for i in order {
        let d = (0..1024)
            .find(|&d: &usize| buckets[i].iter().all(|&(y, _)| ids[y ^ d].is_none()))
            .expect("couldn't place catalog bucket");
        shift[i] = d;
        for &(y, gid) in &buckets[i] {
            assert!(ids[y ^ d].replace(gid).is_none(), "catalog collision");
        }
    }

    let disps = Column::from_fn(10, shift.len(), |i| Bv::new(10, shift[i]));
    let slots = Column::from_fn(20, ids.len(), |i| Bv::new(20, ids[i].unwrap_or(0)));
    args.tables.insert("catalogTunes".into(), crate::relational_algebra::Table::lit(tunes));
    args.tables.insert("catalogBuckets".into(), crate::relational_algebra::Table::lit(disps));
    args.tables.insert("catalogSlots".into(), crate::relational_algebra::Table::lit(slots));
}

// Show obligation by contradiction under Input positive conditions.
// Enumerate cliques through overlapping smaller cliques (plus tests for
// missing edges), exploiting shared computations for all slot pairs (0,j).
fn prove(i: &Instance, ob: &Obligation) -> Thm {
    let mut q = crate::joins::Query::default();
    q.pos = ob.hyps.clone();
    q.pos.push(ob.concl.not());

    let h = factor::prove(&q, |e| script(e, i, ob)).trim_hyps();

    let mut p = Proof::new(&ob.hyps);
    p.disprove::<()>(ob.concl.not(), |p| {
        p.learn(h, |t| t);
        Ok(())
    })
    .unwrap();
    p.prove(ob.concl)
}

fn script(e: &mut Engine, inst: &Instance, ob: &Obligation) -> Step {
    let t = ob.vars[0];
    let p = |i: usize| t.extract(i * 12, 12);
    let ty = |x: Tm| x.extract(10, 2);
    let diag = |x| inst.scalars["Catalog.diag"].at(&[x]);
    let edge = |x, y, k| inst.scalars["Catalog.edge"].at(&[x, y, Tm::nat(3, k)]);
    let before = |x, y| inst.scalars["Catalog.leFirst"].at(&[x, y]);
    let least = inst.scalars["Catalog.least"].at(&[t]);

    // Expose all pairwise comparisons in proof state.
    let mut terms = vec![least];
    for i in 0..6 {
        terms.push(ty(p(i)));
        terms.push(diag(p(i)));
        terms.push(before(p(0), p(i)));
        for j in i + 1..6 {
            terms.push(edge(p(i), p(j), j - i));
        }
    }
    e.touch(&terms)?;

    // From now on, infer relations and evaluate filters without treating
    // the hypotheses as constant true.
    e.focus(&[]);

    // Unary domains and pairs with slot 0.
    let pipe = |e: &mut Engine, j| {
        let r = e.range(p(j), 1 << 12)?;
        e.retain(&r, &[diag(r.pos(0))])
    };
    let root = pipe(e, 0)?;
    let pair = |e: &mut Engine, j| {
        let b = pipe(e, j)?;
        let r = e.eqjoin(&root, &b, ty(root.pos(0)), ty(b.pos(0)))?;
        let (x, y) = (r.pos(0), r.pos(1));
        let r = e.retain(&r, &[before(x, y)])?;
        let some = Tm::any(&(1..6).map(|k| edge(x, y, k)).collect::<Vec<_>>());
        let r = e.retain(&r, &[some])?;
        e.retain(&r, &[edge(x, y, j)])
    };

    // Intersecting 4-cliques 0123 and 0345.
    let c = pair(e, 3)?;
    let check = |i: usize, j: usize| {
        let (x, y) = (i.min(j), i.max(j));
        edge(p(x), p(y), y - x)
    };
    let clique = |e: &mut Engine, i, j| {
        let a = pair(e, i)?;
        let b = pair(e, j)?;
        let r = e.join(&a, &b, &[p(0)])?;
        let r = e.filter(&r, &[check(i, j)])?;
        let r = e.join(&r, &c, &[p(0)])?;
        e.filter(&r, &[check(j, 3), check(i, 3)])
    };
    let plus = clique(e, 1, 2)?;
    let minus = clique(e, 5, 4)?;

    let r = e.join(&plus, &minus, &[p(0), p(3)])?;
    e.filter(&r, &[check(1, 5), check(2, 5), check(1, 4), check(2, 4), least, ob.concl.not()])?;
    Ok(())
}
