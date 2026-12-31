//! Bit masks and sparse expansion; see RA.Mask.
use super::*;

fn bit(x: Tm, i: Tm) -> Tm {
    x.lshr(i).resize(1)
}

impl Proof {
    /// Learn bit(0,i)=0, where bit(m,i) is m.lshr(i).resize(1).
    pub fn mask_zero(&mut self, width: usize, i: Tm) {
        let args = vec![Nat(width), Nat(i.w()), Term(i)];
        self.add(Pf::call(bit(Tm::zero(width), i), zero(), "maskZero", args));
    }

    /// Distribute bit(·,i) over x.not(); see mask_zero. Requires 2^i.w() ≤ x.w().
    pub fn mask_not(&mut self, x: Tm, i: Tm) {
        assert!(i.w() < bits(x.w()));
        let args = vec![Nat(x.w()), Nat(i.w()), Term(x), Term(i), TrueRefl];
        self.add(Pf::call(bit(x.not(), i), bit(x, i).not(), "maskNot", args));
    }

    fn mask_op(&mut self, x: Tm, y: Tm, i: Tm, name: &'static str, op: fn(Tm, Tm) -> Tm) {
        let args = vec![Nat(x.w()), Nat(i.w()), Term(x), Term(y), Term(i)];
        self.add(Pf::call(bit(op(x, y), i), op(bit(x, i), bit(y, i)), name, args));
    }

    /// Distribute bit(·,i) over x.and(y); see mask_zero.
    pub fn mask_and(&mut self, x: Tm, y: Tm, i: Tm) {
        self.mask_op(x, y, i, "maskAnd", Tm::and)
    }

    /// Distribute bit(·,i) over x.or(y); see mask_zero.
    pub fn mask_or(&mut self, x: Tm, y: Tm, i: Tm) {
        self.mask_op(x, y, i, "maskOr", Tm::or)
    }

    /// Given table of masks, row x (known valid), i (known set bit of that mask),
    /// return sorted (row,bit) pairs for all set bits, and valid cursor for (x,i).
    pub fn mask_expand(&mut self, t: Table, x: Tm, i: Tm) -> (Table, Tm) {
        let w = t.w();
        let a = t.bits();
        let b = i.w();
        assert_eq!(bits(w.checked_sub(1).unwrap()), b);

        let mut tags = Column::new(a + b);
        let mut masks = Column::new(w);
        let mut ends = Vec::with_capacity(t.n());
        for (row, m) in t.data().iter().enumerate() {
            let mut run = Bv::zero(w);
            for j in 0..w {
                if !m.bit(j) {
                    continue;
                }
                tags.push(&Bv::new(a, row).app(&Bv::new(b, j)));
                run = run.or(&Bv::new(w, 1).shl(j));
                masks.push(&run);
            }
            ends.push(tags.len().saturating_sub(1));
        }
        let n = tags.len();
        let k = bits(n);
        let tags = Table::intern(tags);
        let masks = Table::intern(masks);
        let ends = Table::intern(Column::from_fn(k, t.n(), |j| Bv::new(k, ends[j])));

        let hi = |j| tags.row(j).extract(b, a);
        let z = Tm::zero(w);
        let j = Tm::index(n);
        let prev = j.sub(Tm::nat(k, 1));
        let reuse = prev.ult(j).and(hi(prev).eqb(hi(j)));
        let add = Tm::nat(w, 1).shl(tags.row(j).resize(b));
        let step = masks.row(j).eqb(add.or(reuse.mux(masks.row(prev), z)));

        let row = Tm::index(t.n());
        let e = ends.row(row);
        let good = hi(e).eqb(row).and(masks.row(e).eqb(t.row(row)));
        let last = self.check_at(t.n(), x, &[], t.row(row).eqb(z).or(e.below(n).and(good)));

        let set = bit(t.row(x), i);
        assert!(self.knows(set), "mask bit must be known");
        let args = vec![
            Nat(n),
            Nat(k),
            Nat(w),
            Nat(a),
            Nat(b),
            Col(tags),
            Col(masks),
            Term(t.row(x)),
            Term(x),
            Term(i),
            Term(ends.row(x)),
            TrueRefl,
            Closed(inverse::rising(tags)),
            Closed(Thm::check(n, &[], step)),
            Pr(self.explain(last, one())),
            Pr(self.explain(set, one())),
        ];
        let target = x.app(i);
        self.add(Pf::call(tags.has(target), one(), "maskExpand", args));
        (tags, tags.rank(target))
    }
}
