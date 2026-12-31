//! Certification of the Tube inner separation DAG.
//!
//! Each trial assigns values to the `actual` fields of its row. The claim excludes all
//! assignments in the row at a given fuel value. A rule can lower this fuel without changing
//! the fields.
//!
//! A row hits if **all** its tests match:
//! * conjunction (cube) of literals `actual[i] = value`, optional except the
//!   last field (square id). All-ones sentinel for omitted literals (i.e.
//!   wildcard; no restriction on actual).
//! * mask literal: `actual[pivot] ∈ mask`, with small-domain pivot (one
//!   of fields 0-5 of width 7).
//!
//! Binary resolution splits the mask literal. All nonpivot literals from
//! each child must be included in the parent. For each child:
//! * Either its mask is full. Then it covers either the pivot value given
//!   by its literal in the pivot field (of the parent), or (if omitted)
//!   the full pivot domain.
//! * Otherwise its pivot must agree with the parent's, and it must have no
//!   pivot literal; it covers its mask set.
//!
//! The two children's coverage must together include the parent mask.
//!
//! Every row also specifies a rank (stamp) and a fuel (positive 32-bit).
//! Children must have *both* no higher stamp and strictly lower fuel.
//! For each group of leaf rows, caller supplies a proof (with fuel reduced
//! by one).

use crate::band_claims::{Builder, Claim, Pack, Session};
use crate::relational_algebra::{Bv, Column, Proof, Table, Thm, Tm, bits};
use std::array::from_fn;
use std::rc::Rc;

mod proof;
mod tables;

pub const TRIAL: &str = "T.Trial";
pub const LESS: &str = "T.trial_less";
pub const CLAIM: &str = "T.Resolution";
const MASK: &str = "T.resolve_mask";
const RANK_W: usize = super::RANK_W;
const FUEL_W: usize = 32;

pub const SMALL: usize = 6;
pub const SQ: usize = 16;
pub type Fields<T> = [T; SQ + 1];
pub const WIDTHS: Fields<usize> = [7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 13, 13, 13, 13, 24, 18];

#[derive(Clone, Copy, Debug)]
pub struct Data {
    pub rank: Tm,
    pub fuel: Tm,
    pub fields: Fields<Tm>,
    pub pivot: Tm, // width 3
    pub mask: Tm,
}

pub fn bit(mask: Tm, value: Tm) -> Tm {
    mask.lshr(value).resize(1)
}

/// High (last) field, the trial's recursion measure.
pub fn fuel(key: Tm) -> Tm {
    key.extract(key.w() - FUEL_W, FUEL_W)
}

impl Data {
    pub fn wild(self, i: usize) -> Tm {
        assert!(i < SQ);
        self.fields[i].eqb(Tm::ones(WIDTHS[i]))
    }
    pub fn literal(self, actual: &Fields<Tm>, i: usize) -> Tm {
        let eq = actual[i].eqb(self.fields[i]);
        if i < SQ { self.wild(i).or(eq) } else { eq }
    }
    pub fn full(self) -> Tm {
        self.mask.eqb(Tm::ones(128))
    }
    pub fn pivot_is(self, i: usize) -> Tm {
        self.pivot.eqb(Tm::nat(3, i))
    }
    pub fn mask_hit(self, actual: &Fields<Tm>) -> Tm {
        self.full().or(Tm::any(&from_fn::<_, SMALL, _>(|i| {
            self.pivot_is(i).and(bit(self.mask, actual[i]))
        })))
    }
    pub fn hit(self, actual: &Fields<Tm>) -> Tm {
        let lits: Fields<Tm> = from_fn(|i| self.literal(actual, i));
        Tm::all(&lits).and(self.mask_hit(actual))
    }
    pub fn guard(self, cert: &Cert, key: Tm) -> Tm {
        fuel(key).eqb(self.fuel).and(self.hit(&cert.actual(key)))
    }

    fn for_leaf(self) -> Self {
        Self { fuel: self.fuel.sub(Tm::nat(FUEL_W, 1)), ..self }
    }
}

/// Provide rows in order. Binary rows first, then one batch for each
/// leaf justification group. Children can be forward references.
pub struct Encoder {
    n: usize,
    groups: Vec<Group>,
    children: [Column; 2],
    tables: tables::Acc,
}

#[derive(Clone, Copy, Debug)]
struct Group {
    name: &'static str,
    off: usize,
    n: usize,
}

impl Encoder {
    /// n = total number of rows.
    pub fn new(n: usize) -> Self {
        Self {
            n,
            groups: vec![],
            children: from_fn(|_| Column::with_capacity(bits(n), n)),
            tables: tables::Acc::new(n),
        }
    }
    /// Next global row index
    pub fn len(&self) -> usize {
        self.tables.len()
    }

    pub fn binary(
        &mut self,
        stamp: usize,
        fuel: u32,
        fields: Fields<u32>,
        pivot: u8,
        mask: u128,
        child: [u32; 2],
    ) {
        assert!(self.groups.is_empty());
        self.tables.push(stamp, fuel, fields, pivot, mask);
        for (col, id) in self.children.iter_mut().zip(child) {
            let id = id as usize;
            assert!(id < self.n);
            col.push(&Bv::new(col.w(), id));
        }
    }
    pub fn leaf_group(&mut self, name: &'static str) {
        assert!(self.groups.iter().all(|g| g.name != name));
        self.groups.push(Group { name, off: self.len(), n: 0 });
    }
    pub fn leaf(&mut self, stamp: usize, fuel: u32, fields: Fields<u32>, pivot: u8, mask: u128) {
        self.groups.last_mut().unwrap().n += 1;
        self.tables.push(stamp, fuel, fields, pivot, mask);
    }

    /// actual: functions of low key part, `Tm::var(key_w-32, 0)`.
    /// key_w **includes** fuel. Trial key layout (low first):
    /// payload then 32-bit fuel.
    pub fn finish(self, actual: Fields<Tm>, key_w: usize) -> Cert {
        assert_eq!(self.len(), self.n);
        assert!(key_w >= FUEL_W);
        assert_eq!(actual.map(Tm::w), WIDTHS);
        let children = self.children.map(Table::lit);
        Cert {
            n: self.n,
            groups: self.groups.into(),
            key_w,
            actual,
            tables: self.tables.finish(children),
            children,
        }
    }
}

#[derive(Clone)]
pub struct Cert {
    /// Aggregate rows.
    pub n: usize,
    groups: Rc<[Group]>,
    key_w: usize,
    actual: Fields<Tm>,
    children: [Table; 2],
    tables: tables::Db,
}

/// Caller registers the per-group Claim via pack.add.
#[derive(Clone)]
pub struct Leaf {
    pub cert: Cert,
    pub off: usize,
    pub n: usize,
}

impl Cert {
    /// Add Claim [CLAIM] over [TRIAL]. Priority 0, stamp rank.
    /// Guard as in [Data::guard]. Valid `ix.below(n)`. Effect false.
    pub fn add(&self, pack: &mut Pack) {
        assert_eq!(self.key_w, pack.schema().w(TRIAL));
        let c = self.clone();
        pack.add(CLAIM, self.claim(self.n, |ix| self.data(ix)), move |s| c.build(s));
        let c = self.clone();
        pack.certify_with(CLAIM, move |b| c.prove(b));
    }

    pub fn leaf(&self, name: &str) -> Leaf {
        let g = self.groups.iter().find(|g| g.name == name).unwrap();
        Leaf { cert: self.clone(), off: g.off, n: g.n }
    }

    pub fn data(&self, ix: Tm) -> Data {
        self.tables.row(ix)
    }

    /// Apply actual to the payload part of a Trial key.
    pub fn actual(&self, key: Tm) -> Fields<Tm> {
        assert_eq!(self.key_w, key.w());
        let payload = key.resize(self.key_w - FUEL_W);
        self.actual.map(crate::band_claims::sub(&[payload]))
    }

    fn claim(&self, n: usize, data: impl FnOnce(Tm) -> Data) -> Claim {
        let key = Tm::var(self.key_w, 0);
        let ix = Tm::var(bits(n), 1);
        let row = data(ix);
        Claim {
            pred: TRIAL.into(),
            ix_w: bits(n),
            rank: row.rank,
            priority: 0,
            valid: ix.below(n),
            guard: row.guard(self, key),
            effect: Tm::bool(false),
        }
    }
}

impl Leaf {
    /// As in [Cert::add], local ix `ix.below(leaf.n)`, reduced fuel.
    /// Register under supplied group name (optional if empty).
    pub fn claim(&self) -> Claim {
        self.cert.claim(self.n, |ix| self.data(ix))
    }

    /// Data as used in this group's claim (in particular top fuel − 1).
    pub fn data(&self, ix: Tm) -> Data {
        let w = bits(self.cert.n);
        self.cert.data(ix.resize(w).add(Tm::nat(w, self.off))).for_leaf()
    }
}
