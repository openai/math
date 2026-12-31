//! Bit-tile rotation. See RA.Transpose for algorithm.
use super::*;

fn bit(x: Tm, i: Tm) -> Tm {
    x.lshr(i).resize(1)
}
fn succ(x: Tm) -> Tm {
    let w = x.w() + 1;
    x.resize(w).add(Tm::nat(w, 1))
}
fn lift(x: Tm, y: Tm) -> Tm {
    let w = x.w();
    x.add(y.resize(w))
}

impl Proof {
    /// Given x.below(m), learn x.app(y).below(n)
    /// (m * 2^y.w() ≤ n).
    pub fn app_bound(&mut self, x: Tm, y: Tm, m: usize, n: usize) {
        assert!(m <= n.checked_shr(y.w().try_into().unwrap()).unwrap_or(0));
        assert!(self.knows(x.below(m)));
        let args = vec![
            Nat(x.w()),
            Nat(y.w()),
            Nat(m),
            Nat(n),
            Term(x),
            Term(y),
            TrueRefl,
            Pr(self.explain(x.below(m), one())),
        ];
        self.add(Pf::call(x.app(y).below(n), one(), "appBound", args));
    }

    /// Given m tiles of size W x W, return rotated tiles.
    ///
    /// Input table has W columns (bits) and (m+1)*W rows (one extra tile).
    /// W = 2^b; use modest b (typically b=6). For bit in tile g, row r,
    /// column c (LSB-first), require g.below(m). Learn its equality with
    /// bit of output in tile g, row c, column !r. The bit syntax is
    /// t.row(g.app(r)).lshr(c).resize(1).
    ///
    /// Requires bits(m)=bits(m+1); clients can pad m accordingly.
    pub fn rotate_tiles(&mut self, t: Table, m: usize, g: Tm, r: Tm, c: Tm) -> Table {
        let a = g.w();
        let b = r.w();
        assert_eq!(c.w(), b);
        let k = a + b;
        let w = t.w();
        assert_eq!(w, 1 << b);
        assert_eq!(a, bits(m + 1));
        let n = (m + 1) * w;
        assert_eq!(t.n(), n);
        assert!(self.knows(g.below(m)));
        let hg = Pr(self.explain(g.below(m), one()));

        let src = g.app(r);
        let dst = g.app(c);
        self.app_bound(g, r, m, n);
        self.app_bound(g, c, m, n - w);
        self.project(g, r);
        self.project(g, c);
        let d = c.sub(r);
        let pos = |s| lift(src, d.resize(s));
        self.add(Pf::call(pos(0), src, "tileZero", vec![Nat(k), Nat(b), Term(src), Term(d)]));

        // First rotation
        let pre = |x: Tm, i: Tm| x.lshr(i).or(x.shl(succ(i.not())));
        let j = Tm::index(n);
        let mut u = Table::map(n, pre(t.row(j), j.resize(b)));
        self.unfold(u, src);
        let x = t.row(src);
        self.add(Pf::call(
            bit(pre(x, r), d),
            bit(x, c),
            "tilePre",
            vec![Nat(b), Term(x), Term(r), Term(c)],
        ));

        // Barrel
        for s in 0..b {
            let stripe = Tm::lit(Bv::from_fn(w, |i| {
                (0..64).map(|j| ((((i * 64 + j) >> s) & 1) as u64) << j).sum()
            }));
            let shift = stripe.and(u.row(j.sub(Tm::nat(k, 1 << s)))).or(stripe.not().and(u.row(j)));
            let v = Table::map(n, shift);
            self.add(Pf::call(
                pos(s + 1).below(n),
                one(),
                "tileBound",
                vec![
                    Nat(n),
                    Nat(a),
                    Nat(b),
                    Nat(m),
                    Nat(s + 1),
                    Term(g),
                    Term(r),
                    Term(d),
                    TrueRefl,
                    hg,
                ],
            ));
            let lhs = self.unfold(v, pos(s + 1));
            self.add(Pf::call(
                bit(lhs, d),
                bit(u.row(pos(s)), d),
                "tileStep",
                vec![
                    Nat(n),
                    Nat(k),
                    Nat(b),
                    Nat(s),
                    Col(u),
                    Term(stripe),
                    Term(src),
                    Term(d),
                    TrueRefl,
                ],
            ));
            u = v;
        }

        // Splice
        let splice =
            |j: Tm, i: Tm| u.row(j).shl(i.not()).or(u.row(j.add(Tm::nat(k, w))).lshr(succ(i)));
        let v = Table::map(n - w, splice(j, j.resize(b)));
        self.unfold(v, dst);
        self.add(Pf::call(
            bit(splice(dst, c), r.not()),
            bit(u.row(pos(b)), d),
            "tilePost",
            vec![Nat(n), Nat(a), Nat(b), Col(u), Term(g), Term(r), Term(c)],
        ));
        assert!(self.equal(bit(x, c), bit(v.row(dst), r.not())));
        v
    }
}
