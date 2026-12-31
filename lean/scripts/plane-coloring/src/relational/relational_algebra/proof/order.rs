use super::*;

impl Proof {
    /// Non-strict inequality x ≤ y encoded as !(y < x).
    pub fn le_trans(&mut self, x: Tm, y: Tm, z: Tm) {
        let h = y.ult(x).not();
        let k = z.ult(y).not();
        assert!(self.knows(h) && self.knows(k));
        self.add(Pf::call(
            z.ult(x).not(),
            one(),
            "weakTrans",
            vec![
                Nat(x.w()),
                Term(x),
                Term(y),
                Term(z),
                Pr(self.explain(h, one())),
                Pr(self.explain(k, one())),
            ],
        ));
    }

    /// Given x < y ≤ z learn x < z.
    pub fn lt_le_trans(&mut self, x: Tm, y: Tm, z: Tm) {
        assert!(self.knows(x.ult(y)));
        self.disprove::<()>(x.ult(z).not(), |p| {
            p.le_trans(y, z, x);
            Ok(())
        })
        .unwrap();
    }

    /// Given x ≤ y < z learn x < z.
    pub fn le_lt_trans(&mut self, x: Tm, y: Tm, z: Tm) {
        assert!(self.knows(y.ult(z)));
        self.disprove::<()>(x.ult(z).not(), |p| {
            p.le_trans(z, x, y);
            Ok(())
        })
        .unwrap();
    }

    /// Given !(x.resize(w+1) < t), learn t < 2^w and !(x < t.resize(w)).
    pub fn threshold_low(&mut self, x: Tm, t: Tm) {
        let w = x.w();
        let top = Tm::lit(Bv::new(w + 1, 1).shl(w));
        let h = x.resize(w + 1).ult(t).not();
        assert!(self.knows(h));
        let both = t.ult(top).and(x.ult(t.resize(w)).not());
        self.add(Pf::call(
            both,
            one(),
            "thresholdLow",
            vec![Nat(w), Term(x), Term(t), Pr(self.explain(h, one()))],
        ));
    }

    /// Learn 0 ≤ x.
    pub fn le_zero_left(&mut self, x: Tm) {
        let c = x.ult(Tm::zero(x.w())).not();
        self.add(Pf::call(c, one(), "leZeroLeft", vec![Nat(x.w()), Term(x)]));
    }

    /// Learn x ≤ not(0).
    pub fn le_max_right(&mut self, x: Tm) {
        let c = Tm::zero(x.w()).not().ult(x).not();
        self.add(Pf::call(c, one(), "leMaxRight", vec![Nat(x.w()), Term(x)]));
    }

    /// Given x ≤ y learn (k++x) ≤ (k++y).
    pub fn le_prefix(&mut self, k: Tm, x: Tm, y: Tm) {
        let h = y.ult(x).not();
        assert!(self.knows(h));
        let c = k.app(y).ult(k.app(x)).not();
        self.add(Pf::call(
            c,
            one(),
            "lePrefix",
            vec![Nat(k.w()), Nat(x.w()), Term(k), Term(x), Term(y), Pr(self.explain(h, one()))],
        ));
    }

    /// Given x < y learn (x++u) ≤ (y++v).
    pub fn le_suffix(&mut self, x: Tm, y: Tm, u: Tm, v: Tm) {
        let h = x.ult(y);
        assert!(self.knows(h));
        let c = y.app(v).ult(x.app(u)).not();
        self.add(Pf::call(
            c,
            one(),
            "leSuffix",
            vec![
                Nat(x.w()),
                Nat(u.w()),
                Term(x),
                Term(y),
                Term(u),
                Term(v),
                Pr(self.explain(h, one())),
            ],
        ));
    }
}
