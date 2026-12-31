//! Small helpers for manual proof scripts in the RA proof IR.
use super::*;

pub fn le(x: Tm, y: Tm) -> Tm {
    y.ult(x).not()
}

pub fn min(x: Tm, y: Tm) -> Tm {
    x.ult(y).mux(x, y)
}

pub fn imp(h: Tm, k: Tm) -> Tm {
    h.not().or(k)
}

pub trait Script {
    /// If x valid (0..n), learn fact by checking the n rows.
    fn check(&mut self, n: I, x: Tm, ok: Tm);
    /// Same, expression in frame columns.
    fn check_on(&mut self, f: &Frame, ok: Tm);
    /// Two branches, both contradictory (f is needed only to prove this).
    fn both(&mut self, c: Tm, f: impl FnMut(&mut Self, bool));
    /// Learn goal. f proves contradiction from its negation.
    fn goal(&mut self, g: Tm, f: impl FnOnce(&mut Self));
    fn lt_min(&mut self, x: Tm, y: Tm, z: Tm);
    /// Cases by disjunction. (f) must deduce contradiction
    /// in the given branch (assuming the disjunct).
    fn each(&mut self, cases: &[Tm], f: impl FnMut(&mut Self, I));
}

impl Script for Proof {
    fn check(&mut self, n: I, x: Tm, ok: Tm) {
        self.check_at(n, x, &[], ok);
    }
    fn check_on(&mut self, f: &Frame, ok: Tm) {
        let ok = f.expr(self, ok);
        self.check(f.n(), f.i(), ok);
    }
    fn both(&mut self, c: Tm, mut f: impl FnMut(&mut Self, bool)) {
        self.cases::<()>(c, |p, b| {
            f(p, b);
            Ok(())
        })
        .unwrap();
    }
    fn goal(&mut self, g: Tm, f: impl FnOnce(&mut Self)) {
        self.disprove::<()>(g.not(), |p| {
            f(p);
            Ok(())
        })
        .unwrap();
        assert!(self.knows(g));
    }
    fn lt_min(&mut self, x: Tm, y: Tm, z: Tm) {
        assert!(self.knows(x.ult(y)) && self.knows(x.ult(z)));
        self.goal(x.ult(min(y, z)), |p| p.both(y.ult(z), |_, _| {}));
    }
    fn each(&mut self, cases: &[Tm], mut f: impl FnMut(&mut Self, I)) {
        assert!(self.knows(Tm::any(cases)));
        for (i, &h) in cases.iter().enumerate() {
            if !self.knows(h.not()) {
                self.disprove::<()>(h, |p| {
                    f(p, i);
                    Ok(())
                })
                .unwrap();
            }
        }
        assert!(self.contradiction());
    }
}

/// Unary identity frame over proof cursor.
pub fn rows(n: I, i: Tm) -> Frame {
    Frame::new(n, i, vec![Tm::index(n)])
}

/// Row product with a small BV domain. Cursor is just concat.
/// Frame inherits row-space for expression placement.
pub fn product(p: &mut Proof, n: I, i: Tm, v: Tm) -> Frame {
    let w = v.w();
    let total = n.checked_mul(1 << w).unwrap();
    assert!(n > 0 && i.w() == bits(n));

    let idx = i.app(v);
    let high = Tm::ones(w);
    p.le_max_right(v);
    p.le_prefix(i, v, high);
    p.check(n, i, Tm::index(n).app(high).below(total));
    p.le_lt_trans(idx, i.app(high), Tm::nat(idx.w(), total));
    p.project(i, v);

    let k = Tm::index(total);
    let proj = Table::map(total, k.extract(w, i.w()));
    p.unfold(proj, idx);
    Frame::via(total, idx, &[(&rows(n, i), proj, true)]).with(vec![proj.row(k), k.resize(w)])
}
