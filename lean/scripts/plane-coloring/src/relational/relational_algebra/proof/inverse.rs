//! Stable-permutation witness by strict ordering. See RA.Inverse.
use super::*;

/// Universal unary check that the column rises strictly.
pub(super) fn rising(t: Table) -> Thm {
    let n = t.n();
    let j = Tm::index(n);
    let prev = j.sub(Tm::nat(j.w(), 1));
    let ok = j.eqb(Tm::zero(j.w())).or(t.row(prev).ult(t.row(j)));
    Thm::check(n, &[], ok)
}

fn known(p: &mut Proof, b: Tm) -> Arg {
    assert!(p.knows(b));
    Pr(p.explain(b, one()))
}

impl Proof {
    /// Learn keys.rank(keys.row(i))=i. Requires i.below(keys.n()) and keys
    /// strictly sorted (generates a unary check on consecutive pairs).
    pub fn rank_inverse(&mut self, keys: Table, i: Tm) {
        let n = keys.n();
        let args = vec![
            Nat(n),
            Nat(keys.bits()),
            Nat(keys.w()),
            Col(keys),
            Term(i),
            TrueRefl,
            Closed(rising(keys)),
            known(self, i.below(n)),
        ];
        self.add(Pf::call(keys.rank(keys.row(i)), i, "rankInverse", args));
    }

    /// If perm argsorts key (stable), return a position j known to satisfy
    /// j.below(perm.n()) and perm.row(j)=i. Requires i.below(perm.n()).
    ///
    /// Generates unary checks retrieving keys along perm, avoiding a gather
    /// by the *inverse* permutation. Useful when the returned position is
    /// only used symbolically, not itself computed at scale.
    pub fn invert(&mut self, key: Table, perm: Table, i: Tm) -> Tm {
        let n = perm.n();
        let k = perm.bits();
        assert_eq!(key.n(), n);
        assert_eq!(perm.w(), k);
        let pair = |a| key.row(a).app(a);
        let x = Tm::index(n);
        let y = perm.row(x);
        let tags = Table::map(n, pair(y));
        let valid = y.below(n).and(tags.row(x).eqb(pair(y)));

        let args = vec![
            Nat(n),
            Nat(k),
            Nat(key.w()),
            Col(key),
            Col(perm),
            Col(tags),
            Term(i),
            TrueRefl,
            Closed(rising(tags)),
            Closed(Thm::check(n, &[], valid)),
            known(self, i.below(n)),
        ];
        // Keep the cursor term shallow by introducing a named table.
        let inv = Table::map(n, tags.rank(pair(x)));
        let pos = self.unfold(inv, i);
        let claim = pos.below(n).and(perm.row(pos).eqb(i));
        self.add(Pf::call(claim, one(), "permInverse", args));
        inv.row(i)
    }
}
