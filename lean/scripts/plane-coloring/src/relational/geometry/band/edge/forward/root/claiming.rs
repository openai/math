//! On-demand lookup of the applicable root pair loss.
//!
//! Route to the corresponding Pin job for angular losses; Star adapter
//! handles its own losses. Full Pack uses an external for the lookup;
//! compact Pack contains only demanded entries, and uses only RA terms.

use super::*;
use crate::band_claims::Claim;
use crate::relational_algebra::{Bv, Column, External, Table, Tm};
use register::{LINK, SP, Y};

const TAIL: I = Y + 4 + Y;
const PRED: &str = "E.Pair";
const HOOK: &str = "E.RootBan";
const PRIVATE: &str = "E.RootBlockedProof";

impl Life {
    pub(super) fn death(&self, x: I, d: I, y: I) -> Option<(I, I)> {
        let &(sp, i) = self.index.get(x)?;
        let &(s, j) = self.index.get(y)?;
        if sp != s || sp == OUT.0 || (d == 0 && x != y) {
            return None;
        }
        let z = |p| {
            let q: Ray = rays()[p];
            Zone { slot: q.slot(), layer: q.end() as I }
        };
        let (a, b) = (z(x), z(y));
        let mut k = a.orders(b).find(|&k| gap(a.slot, b.slot, k) == d)?;
        if i < j {
            k = 2 - k;
        }
        let step = self.times[sp].0[tri(i.max(j)) + i.min(j)][k];
        (step != LIVE).then_some((sp, step as I))
    }

    /// Token x,d,y → option(sp,step). Out of range step denotes None.
    fn describe(&self, col: &Column) -> Column {
        Column::from_fn(SP + crate::relational_algebra::bits(self.steps.len()), col.len(), |i| {
            let t = col.get(i).to_usize();
            let (sp, n) = self
                .death(t & ((1 << Y) - 1), t >> Y & 15, t >> (Y + 4))
                .unwrap_or((0, self.steps.len()));
            Bv::new(SP + crate::relational_algebra::bits(self.steps.len()), sp | (n << SP))
        })
    }
}

pub(super) fn install(p: &mut Pack, f: &EdgeData) {
    let group = if p.prev().is_some() { PRIVATE } else { HOOK };
    let l = &f.root.life;
    let roots = Table::lit(Column::from_fn(LINK, book().sp.len(), |s| {
        let lk = L::root(s).pack();
        Bv::from_fn(LINK, |i| (lk >> (64 * i)) as u64)
    }));
    let n = l.steps.len();
    let ranks = Table::lit(Column::from_fn(RANK_W, n, |i| Bv::new(RANK_W, l.steps[i].0)));
    if let Some(d) = p.prev() {
        blocked(p, d, l, ranks);
    }
    let reason = Table::lit(Column::from_fn(2, n, |i| {
        Bv::new(
            2,
            match cause(l.steps[i].1) {
                Cause::Angular => 0,
                Cause::Star => 1,
                Cause::Both(..) => 2,
            },
        )
    }));
    let jobs = Table::lit(Column::from_fn(32, n, |i| Bv::new(32, l.steps[i].1.unwrap_or(0) as I)));

    let ext = p.prev().is_none().then(|| {
        let l = Arc::clone(l);
        External::new(TAIL, SP + crate::relational_algebra::bits(n), move |c| l.describe(c))
    });

    for (r, name) in BANS.into_iter().enumerate() {
        let star = r == 1;
        let both = r == 2;
        if p.prev().is_some() && both {
            p.on_group(PRED, group, |s, a| s.invoke_at(a, "E.RootBothProof"));
            continue;
        }
        if p.prev().is_some() && !star {
            // In compact, cite Group directly on this Pair key. If an
            // angular loss was cited during retro, the demand induced
            // a Pair target for the corresponding job; compact boundary
            // therefore has reason to ban this key. Compact angular bans
            // no longer use the job index.
            p.on_group(PRED, group, |s, a| angle_support::ban(s, a, "E", Tm::zero(32)));
            continue;
        }
        let k = p.schema().key(PRED);
        let tail = k.extract(LINK, TAIL);
        let (ix, key, detail, choose, on) = if let Some(d) = p.prev() {
            let keys = d.sorted(name, TAIL);
            let ix = Tm::var(crate::relational_algebra::bits(keys.len()), 1);
            let aux = Table::lit(l.describe(&keys));
            let keys = Table::lit(keys);
            (ix, keys.row(ix), aux.row(ix), keys.rank(tail), Some(ix.below(keys.n())))
        } else {
            let ix = Tm::var(TAIL, 1);
            (ix, ix, ext.unwrap().call(ix), tail, None)
        };
        let sp = detail.resize(SP);
        let step = detail.extract(SP, crate::relational_algebra::bits(n));
        let valid = on.unwrap_or_else(|| step.below(n).and(reason.row(step).eqb(Tm::nat(2, r))));

        p.add(
            name,
            Claim {
                pred: PRED.into(),
                ix_w: ix.w(),
                rank: ranks.row(step),
                priority: if group == HOOK { 100 } else { 99 },
                valid,
                guard: k.eqb(key.app(roots.row(sp))),
                effect: Tm::bool(false),
            },
            move |s| {
                let a = s.root();
                if star {
                    s.invoke_at(a, "E.RootStarProof");
                } else if both {
                    // Full-only synthetic; custom retro routes the demand.
                } else {
                    let job = jobs.row(step).add(sp.resize(32));
                    angle_support::ban(s, a, "E", job);
                }
            },
        );
        p.on_group(PRED, group, move |s, a| {
            s.cite_dynamic(a, name, choose);
        });
        // Root losses themselves may be expensive (especially Pin).
        // By default prefer other, cheaper ways to prove a missing pair.
        p.weight.insert(name.into(), 800);
    }

    p.on(PRED, |s, a| {
        let b = s.call(a, "E.PairSlice", Tm::zero(3)).atoms[0];
        s.invoke_at(b, HOOK);
    });
}

/// Compact-side root ban for use inside the proofs of pair losses in
/// other rows. Guard and dynamic parameters intentionally use only the
/// projection of the key; this helps blocked checks share across rows.
/// Uses same death step numbers and ranks as BANS.
fn blocked(p: &mut Pack, d: &crate::band_claims::Demand, l: &Life, ranks: Table) {
    const WIDTH: I = TAIL + SP;
    fn proj(k: Tm) -> Tm {
        k.extract(LINK, TAIL).app(k.resize(SP))
    }

    // Rows: low step, sp, tail (therefore sorted by tail).
    let mut tails: Vec<_> = vec![];
    for name in BANS {
        tails.extend(d.sorted(name, TAIL).iter().map(|v| v.to_usize()));
    }
    tails.sort_unstable();
    let n = tails.len();
    let sw = crate::relational_algebra::bits(l.steps.len());
    let table = Table::lit(Column::from_fn(WIDTH + sw, n, |i| {
        let t = tails[i];
        let (sp, step) = l.death(t & ((1 << Y) - 1), t >> Y & 15, t >> (Y + 4)).unwrap();
        Bv::new(WIDTH + sw, step | ((sp | (t << SP)) << sw))
    }));
    let ix_w = crate::relational_algebra::bits(n);
    let ix = Tm::var(ix_w, 1);
    let row = table.row(ix);
    let pack = proj(p.schema().key(PRED));
    p.add(
        HOOK,
        Claim {
            pred: PRED.into(),
            ix_w,
            valid: ix.below(n),
            rank: ranks.row(row.resize(sw)),
            priority: 100,
            guard: pack.eqb(row.extract(sw, WIDTH)),
            effect: Tm::bool(false),
        },
        |s| {
            let a = s.call(s.root(), "E.PairSlice", Tm::zero(3)).atoms[0];
            s.invoke_at(a, PRIVATE);
        },
    );

    if n > 0 {
        p.on_group(PRED, HOOK, move |s, a| {
            let i = s.cite_dynamic(a, HOOK, table.rank(pack.app(Tm::zero(sw))));
            // The choice and test of this dynamic rule only depend on
            // the pair key via its 47-bit projection.
            let r = s.config().dynamic.get_mut(&i).unwrap();
            r.inputs[0] = proj(r.inputs[0]);
            let mut reduce =
                Tm::transform(|t, n| if t == pack { Tm::var(WIDTH, 0) } else { n.tm() });
            r.choose = reduce(r.choose);
            r.test = reduce(r.test);
        });
    }
}

impl EdgeData {
    pub fn root_death(&self, x: I, d: I, y: I) -> Option<Stamp> {
        let l = &self.root.life;
        l.death(x, d, y).map(|(_, i)| l.steps[i].0)
    }
}
