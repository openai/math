//! Raw whitelist: monotone over demanded phases, independent of beams.
//! Full-pass claim is solely a slicer token; actual claim used in the
//! compact pass.
//!

use super::*;
use crate::relational_algebra::{Bv, Column, Table, Tm};

mod cover;
mod dict;
pub use cover::*;

fn tab(n: I, w: I, mut f: impl FnMut(I) -> I) -> Table {
    Table::intern(Column::from_fn(w, n, |i| {
        let x = f(i);
        assert!(crate::relational_algebra::bits(x) <= w);
        Bv::new(w, x)
    }))
}

pub const RAW: &str = "T.Raw";
const RWL: &str = "E.RWL";
const SP: I = 7;

/// Site loss requests depend on all root ray whitelists on that square.
fn retro(sites: &[Site], ix: &Column) -> Vec<(String, Column)> {
    let mut keys = std::collections::BTreeSet::new();
    for j in 0..ix.len() {
        let s = sites[ix.get(j).to_usize()];
        for a in s.job.data.arcs() {
            assert!(crate::relational_algebra::bits(a.id) <= SP);
            keys.insert((s.phase.snap.open << SP) | a.id);
        }
    }
    let mut col = Column::new(SP + RANK_W);
    for k in keys {
        col.push(&Bv::new(SP + RANK_W, k));
    }
    vec![(RWL.to_owned(), col)]
}

pub(super) fn register<'a>(
    f: &'a TubeData,
    k: &'a BandData,
    registry: &'a crate::relational_rules::Instance,
    p: &mut Register<'a>,
    keys: Keys,
) -> Option<Cover> {
    let key = Tm::var(SCENE + SHOT, 0);
    let site = Tm::var(JOB, 1);
    let sq = key.extract(0, SQ);
    let open = keys.open.row(site);
    let mut claim = crate::band_claims::Claim {
        pred: "T.Sym".to_owned(),
        ix_w: JOB,
        valid: keys.valid(site),
        rank: open.add(Tm::nat(RANK_W, 64)),
        priority: 1,
        guard: sq.eqb(keys.sq.row(site)),
        effect: Tm::bool(true),
    };

    let sites = f.jobs();
    let Some(prev) = p.prev() else {
        p.add(RAW, claim, |_| ());
        p.custom(RAW, move |_, _, ix| retro(&sites, ix));
        return None;
    };

    let used: Vec<_> = (0..keys.n()).map(|i| prev.contains(RAW, &Bv::new(JOB, i))).collect();
    claim.valid = claim.valid.and(tab(keys.n(), 1, |i| used[i] as I).row(site));
    let d = dict::Dict::build(&sites, used);
    let cover = d.cover();

    let shot = key.extract(SCENE, SHOT);
    claim.effect = cover.valid(open, sq, shot, cover.decode(sq, shot));

    proof::install(k, registry, p, keys, d, cover, claim);
    Some(cover)
}
mod proof;
