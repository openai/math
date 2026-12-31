use super::*;
use crate::band_claims::{Atom, Claim, Session};
use crate::relational_algebra::{Bv, Column, Table, Tm};

/// One requested ban, within a Site.
///
/// All adjacent port pairs must appear in Duo table. The partial
/// mask must fail (coverage miss) or, with vote, that vote may
/// be unsupported by it. For full beams at a full job both
/// alternatives also use the final mask after AC.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Query {
    /// Atlas corner order; site domain indices
    pub base: [Option<I>; 4],
    /// A `Has` ban has no vote. For a vote ban, the pair contains the arc's local
    /// index (`bar[0]`) and the ray's local index in the `snap` lane.
    pub vote: Option<(I, I)>,
}

pub const BAN: &str = "T.Ban";
const ARC: I = 10;
const DOM: I = 19;
/// Full retro token width; indices +1 with zero sentinel
pub const WIDTH: I = JOB + 4 * DOM + ARC + RAY;

const PRED: &str = "T.Part";
const W: I = 4 + SCENE + 1 + BAR + RAY;

fn bv(w: I, x: I) -> Bv {
    assert!(crate::relational_algebra::bits(x) <= w);
    Bv::new(w, x)
}

impl Query {
    pub fn encode(&self, site: I) -> Bv {
        let [a, b, c, d] = self.base.map(|x| bv(DOM, x.map_or(0, |p| p + 1)));
        let (h, y) = self.vote.map_or((0, 0), |(h, y)| (h + 1, y));
        Bv::pack(&[bv(JOB, site), a, b, c, d, bv(ARC, h), bv(RAY, y)])
    }
    pub fn decode(x: Bv) -> (I, Query) {
        assert_eq!(x.w(), WIDTH);
        let mut off = 0;
        let mut read = |w| {
            let a = x.extract(off, w);
            off += w;
            a.to_usize()
        };
        let site = read(JOB);
        let base = from_fn(|_| read(DOM).checked_sub(1));
        let vote = read(ARC).checked_sub(1).map(|h| (h, read(RAY)));
        (site, Query { base, vote })
    }
    fn key(&self, t: Site) -> Bv {
        let data = &t.job.data;
        let mut m = 0;
        let [a, b, c, d] = from_fn(|u| {
            bv(
                PORT,
                self.base[u].map_or(0, |p| {
                    m |= 1 << u;
                    port(data.dom[u][p])
                }),
            )
        });
        let (bar, y) = self.vote.map_or((0, 0), |(h, y)| {
            let arc = &data.arcs()[h];
            (arc.bar[0], t.phase.snap.lanes[&arc.id].ids[y])
        });
        Bv::pack(&[
            bv(4, m),
            bv(SQ, data.sq),
            a,
            b,
            c,
            d,
            Bv::bool(self.vote.is_some()),
            bv(BAR, bar),
            bv(RAY, y),
        ])
    }
}

fn rank(keys: Keys, id: Tm) -> Tm {
    keys.pre.row(id).sub(Tm::nat(RANK_W, 64))
}

pub(super) fn register<'a>(
    f: &'a TubeData,
    _k: &'a BandData,
    _i: &'a crate::relational_rules::Instance,
    p: &mut Register<'a>,
    keys: Keys,
    _cover: Option<raw::Cover>,
) {
    let Some(prev) = p.prev() else {
        // Synthetic retro task, no direct users.
        let id = Tm::var(WIDTH, 1).resize(JOB);
        p.add(
            BAN,
            Claim {
                pred: PRED.into(),
                ix_w: WIDTH,
                rank: rank(keys, id),
                priority: 0,
                valid: keys.valid(id),
                guard: Tm::bool(false),
                effect: Tm::bool(false),
            },
            |_| {},
        );
        trace::retro(f, p.pack());
        return;
    };

    let input = certificate::Input::new(f, prev);
    let table = input.table;
    let ids = input.ids;
    let ix = Tm::var(table.bits(), 1);
    let k = Tm::var(W, 0);
    let claim = Claim {
        pred: PRED.into(),
        ix_w: ix.w(),
        rank: rank(keys, ids.row(ix)),
        priority: 0,
        valid: ix.below(table.n()),
        guard: k.eqb(table.row(ix)),
        effect: Tm::bool(false),
    };
    input.add(_i, p, keys, _cover.unwrap(), claim);
    p.on_group(PRED, BAN, move |s, a| {
        s.cite_dynamic(a, BAN, table.rank(k));
    });
}

mod certificate;
mod conflict;
mod refute;
mod trace;
