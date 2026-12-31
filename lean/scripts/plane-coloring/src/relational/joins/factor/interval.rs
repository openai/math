//! Joins with a residual inequality. Encode as key interval:
//! equality keys in the high bits, comparison field in low bits,
//! plus one trailing bit in the strict case (so interval endpoints
//! land just between field values).

use super::*;

impl Engine {
    /// Join matching on both equal keys and (`left < right`), locating
    /// terms as [Engine::locate]. Inequality required known in proof
    /// (encoded with one trailing bit). Within each left row,
    /// stable sorted by right field.
    #[track_caller]
    pub fn join_range(&mut self, r: &Rel, s: &Rel, keys: &[Tm], left: Tm, right: Tm) -> Step<Rel> {
        let mut l = self.locate(r, &[keys, &[left]].concat())?;
        let mut rs = self.locate(s, &[keys, &[right]].concat())?;
        let x = l.pop().unwrap();
        let y = rs.pop().unwrap();
        self.rangejoin(r, s, Tm::pack(&l), Tm::pack(&rs), x, y)
    }

    /// Positional variant of [Engine::join_range].
    #[track_caller]
    pub fn rangejoin(
        &mut self,
        r: &Rel,
        s: &Rel,
        lkey: Tm,
        rkey: Tm,
        left: Tm,
        right: Tm,
    ) -> Step<Rel> {
        let (zero, one) = (Tm::bool(false), Tm::bool(true));
        let p = self.proof();

        p.le_suffix(r.at(left), s.at(right), one, zero);
        let point = right.app(zero);
        p.le_max_right(s.at(point));
        let low = left.app(one);
        let high = Tm::zero(low.w()).not();

        p.le_prefix(r.at(lkey), r.at(low), s.at(point));
        p.le_prefix(r.at(lkey), s.at(point), r.at(high));
        self.bandjoin(r, s, lkey.app(low), lkey.app(high), rkey.app(point))
    }
}
