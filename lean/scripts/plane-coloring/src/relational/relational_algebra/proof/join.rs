//! Macros for coverage steps.
use super::*;

/// Projection from compacted rows to source mask table row indices.
#[derive(Clone, Copy, Debug)]
pub struct Filter {
    mask: Table,
    proj: Table,
    inv: Option<Table>,
}

thread_local! {
    static FILTERS: RefCell<HashMap<Table,Filter>> = RefCell::default();
}

fn identity(n: usize) -> Table {
    Table::map(n, Tm::index(n))
}

/// Make a compact index for rows where mask = 1.
pub fn filter(mask: Table) -> Filter {
    if let Some(f) = FILTERS.with_borrow(|m| m.get(&mask).copied()) {
        return f;
    }
    assert_eq!(mask.w(), 1);
    let bitsrc = mask.data();
    let n: usize = bitsrc.words().iter().map(|w| w.count_ones() as usize).sum();
    let (proj, inv) = if n == mask.n() {
        (identity(n), None)
    } else if n == 0 {
        (Table::map(0, Tm::zero(mask.bits())), None)
    } else {
        let mut p = Column::with_capacity(mask.bits(), n);
        let q = Column::from_fn(bits(n), mask.n(), |i| {
            let j = p.len();
            if bitsrc.word(i, 0) != 0 {
                p.push(&Bv::new(mask.bits(), i));
            }
            Bv::new(bits(n), j)
        });
        (Table::intern(p), Some(Table::intern(q)))
    };
    let f = Filter { mask, proj, inv };
    FILTERS.with_borrow_mut(|m| m.insert(mask, f));
    f
}

impl Filter {
    pub fn proj(self) -> Table {
        self.proj
    }
    pub fn n(self) -> usize {
        self.proj.n()
    }

    /// Requires i.below(mask.n()) and mask.row(i) known.
    /// Returns j; learns j.below(self.n()) and proj.row(j)=i.
    pub fn prove(self, p: &mut Proof, i: Tm) -> Tm {
        let m = self.mask.n();
        if self.n() == m {
            p.unfold(self.proj, i);
            i
        } else {
            let x = Tm::index(m);
            if let Some(inv) = self.inv {
                let y = inv.row(x);
                p.check_at(
                    m,
                    i,
                    &[self.mask.row(x)],
                    y.below(self.n()).and(self.proj.row(y).eqb(x)),
                );
                inv.row(i)
            } else {
                p.check_at(m, i, &[self.mask.row(x)], zero());
                Tm::zero(0)
            }
        }
    }
}

// Closed interval (in particular, equality) join.
//
// Left index i contributes a block of output indices, one for each
// matching right row in stable sorted order. We certify coverage symbolically:
//
// * Take a sorted right key table V. Show each right row is represented
//   there (including a map back, since duplicates matter).
// * Supply a nondecreasing output end offset E for each left row and a
//   translation d mapping output index to right sorted index within the
//   block. Verify, once per left row, that tabs just outside this translated
//   interval bracket the join interval, so all matches are covered.
// * Step.joinSegment: given a match i, p, the candidate output index p-d
//   indeed belongs to the block and decodes both i (via rank on E) and p.
//
// Thus the unary checks here are only over the two input sizes;
// costs proportional to output size mainly arise later if a consumer
// actually uses the projections.

/// An interval join plan.
#[derive(Clone, Copy, Debug)]
pub struct Join {
    low: Table,
    high: Table,
    b: Right,
    ends: Table,
    delta: Table,
    left: Table,
    to_pos: Table,
    right: Table,
}
#[derive(Clone, Copy, Debug)]
struct Right {
    sorted: Table,
    perm: Option<(Table, Table)>, // original keys, sorted→orig
}

thread_local! {
    static RIGHTS: RefCell<HashMap<Table,Right>> = RefCell::default();
    static JOINS: RefCell<HashMap<(Table,Table,Table),Join>> = RefCell::default();
}

fn cmp(x: &Column, i: usize, y: &Column, j: usize) -> std::cmp::Ordering {
    for h in (0..x.w().div_ceil(64)).rev() {
        let c = x.word(i, h).cmp(&y.word(j, h));
        if c.is_ne() {
            return c;
        }
    }
    std::cmp::Ordering::Equal
}

impl Right {
    fn new(t: Table) -> Self {
        if let Some(r) = RIGHTS.with_borrow(|m| m.get(&t).copied()) {
            return r;
        }
        let p = t.data().argsort();
        let r = if p.iter().copied().eq(0..t.n()) {
            Self { sorted: t, perm: None }
        } else {
            let back = Table::intern(Column::from_fn(t.bits(), t.n(), |i| Bv::new(t.bits(), p[i])));
            let sorted = Table::map(t.n(), t.row(back.row(Tm::index(t.n()))));
            Self { sorted, perm: Some((t, back)) }
        };
        RIGHTS.with_borrow_mut(|m| m.insert(t, r));
        r
    }

    // Returns sorted position pos, proves valid, same key, back(pos)=i.
    fn position(self, p: &mut Proof, i: Tm) -> Tm {
        if let Some((key, back)) = self.perm {
            let pos = p.invert(key, back, i);
            p.unfold(self.sorted, pos);
            pos
        } else {
            i
        }
    }
    fn orig(self, pos: Tm) -> Tm {
        self.perm.map_or(pos, |(_, back)| back.row(pos))
    }
}

/// Special case of [bandjoin]: stable equality join (output ordered
/// as in the Cartesian product). Inputs are key columns.
pub fn eqjoin(a: Table, b: Table, max_rows: usize) -> Result<Join, usize> {
    bandjoin(a, a, b, max_rows)
}

/// Plans an interval join: a right key matches the left row if between
/// low and high inclusive. Sort order: left row, right key, right row.
/// Error reports output size (if it exceeds max_rows). As elsewhere
/// assumes sizes fit usize.
pub fn bandjoin(low: Table, high: Table, b: Table, max_rows: usize) -> Result<Join, usize> {
    let key = (low, high, b);
    if let Some(j) = JOINS.with_borrow(|m| m.get(&key).copied()) {
        return if j.n() > max_rows { Err(j.n()) } else { Ok(j) };
    }
    assert_eq!(low.w(), b.w());
    assert_eq!(high.w(), b.w());
    assert_eq!(low.n(), high.n());
    let r = Right::new(b);
    let y = r.sorted.data();
    let mut intervals = vec![(0, 0); low.n()];
    let (mut lo, mut hi) = (0, 0);
    {
        let x = low.data();
        for i in x.argsort() {
            while lo < y.len() && cmp(&y, lo, &x, i).is_lt() {
                lo += 1;
            }
            if low == high {
                hi = hi.max(lo);
                while hi < y.len() && cmp(&y, hi, &x, i).is_eq() {
                    hi += 1;
                }
            }
            intervals[i] = (lo, hi);
        }
    }
    if low != high {
        let x = high.data();
        for i in x.argsort() {
            while hi < y.len() && cmp(&y, hi, &x, i).is_le() {
                hi += 1;
            }
            let (lo, end) = &mut intervals[i];
            *end = hi.max(*lo);
        }
    }
    let n: usize = intervals.iter().map(|(l, h)| h - l).sum();
    if n > max_rows {
        return Err(n);
    }

    let w = bits(n.max(b.n()));
    let mut start = 0;
    let mut e = Column::with_capacity(w, low.n());
    let mut d = Column::with_capacity(w, low.n());
    for (l, h) in intervals {
        d.push(&Bv::new(w, l.wrapping_sub(start)));
        start += h - l;
        e.push(&Bv::new(w, start));
    }
    let ends = Table::intern(e);
    let delta = Table::intern(d);
    let k = Tm::index(n);
    let i = owner(ends, k);
    let left = Table::map(n, i);
    let pos = translate(delta.row(i), k, b.bits());
    let to_pos = Table::map(n, pos);
    let right = Table::map(n, r.orig(pos));
    let j = Join { low, high, b: r, ends, delta, left, to_pos, right };
    JOINS.with_borrow_mut(|m| m.insert(key, j));
    Ok(j)
}

fn dec(t: Tm) -> Tm {
    t.sub(Tm::nat(t.w(), 1))
}
fn owner(e: Table, s: Tm) -> Tm {
    e.rank(s.resize(e.w()).add(Tm::nat(e.w(), 1)))
}
fn translate(d: Tm, s: Tm, pos_width: usize) -> Tm {
    s.resize(d.w()).add(d).resize(pos_width)
}

impl Join {
    pub fn n(self) -> usize {
        self.left.n()
    }
    pub fn left(self) -> Table {
        self.left
    }
    pub fn right(self) -> Table {
        self.right
    }

    /// Right projection can go via the space of sorted positions.
    /// Returns projection (join row → sorted position), permutation
    /// (sorted position → right row, or None for identity).
    ///
    /// After prove with result s: this projected position at s is
    /// known in bounds; the permutation row there is known equal to j.
    pub fn via_sorted(self) -> (Table, Option<Table>) {
        (self.to_pos, self.b.perm.map(|(_, back)| back))
    }

    fn ok(self, i: Tm) -> Tm {
        let e = self.ends;
        let v = self.b.sorted;
        let w = e.w();
        let m = Tm::nat(w, v.n());
        let d = self.delta.row(i);
        let lo = e.row(dec(i)).add(d);
        let hi = e.row(i).add(d);
        Tm::all(&[
            Tm::nat(w, self.n()).ult(e.row(i)).not(),
            m.ult(lo).not(),
            lo.eqb(Tm::zero(w)).or(v.row(dec(lo)).ult(self.low.row(i))),
            hi.ult(m).not().or(self.high.row(i).ult(v.row(hi))),
        ])
    }

    /// Requires i and j valid (below input sizes) and both matching
    /// inequalities (low(i) ≤ key(j) and key(j) ≤ high(i), encoded
    /// as negated strict inequalities) known. For an [eqjoin], equality
    /// of key rows suffices instead.
    /// Returns s; learns s.below(self.n()), left.row(s)=i, right.row(s)=j.
    pub fn prove(self, p: &mut Proof, i: Tm, j: Tm) -> Tm {
        let pos = self.b.position(p, j);
        let e = self.ends;
        let v = self.b.sorted;
        let w = e.w();
        let low = self.low.row(i);
        let high = self.high.row(i);
        if low == high {
            p.ult_self(low);
        }
        let d = self.delta.row(i);
        let s = pos.resize(w).sub(d).resize(bits(self.n()));

        let ok = p.check_at(e.n(), i, &[], self.ok(Tm::index(e.n())));
        let mut truth = |t| {
            assert!(p.knows(t));
            Pr(p.explain(t, one()))
        };
        let args = vec![
            Nat(e.n()),
            Nat(v.n()),
            Nat(self.n()),
            Nat(i.w()),
            Nat(pos.w()),
            Nat(s.w()),
            Nat(w),
            Nat(v.w()),
            Col(e),
            Col(v),
            Term(i),
            Term(pos),
            Term(low),
            Term(high),
            Term(d),
            TrueRefl,
            Sorted(e),
            Sorted(v),
            truth(i.below(e.n())),
            truth(pos.below(v.n())),
            truth(v.row(pos).ult(low).not()),
            truth(high.ult(v.row(pos)).not()),
            truth(ok),
        ];
        let concl =
            Tm::all(&[s.below(self.n()), owner(e, s).eqb(i), translate(d, s, v.bits()).eqb(pos)]);
        p.add(Pf::call(concl, one(), "joinSegment", args));

        p.unfold(self.left(), s);
        p.unfold(self.right(), s);
        if self.b.perm.is_some() {
            p.unfold(self.to_pos, s);
        }
        debug_assert!(p.equal(self.left().row(s), i));
        debug_assert!(p.equal(self.right().row(s), j));
        s
    }
}
