//! Whitelists of endpoint ports, one per spine/side/frontier triple.
//!
//! Validation proceeds from one frontier to the next:
//!
//! * A required row at epoch e>0 must project to a required row
//!   at epoch e−1 (`Lease.step`).
//! * Scan the old whitelist to enumerate parent rows.
//!   Existing bans (on nodes and edges) can exclude some parents.
//! * Expand the remainder to candidate children by joining through
//!   the directory,
//!   first on the context, then on the group element.
//!   Bans on nodes/symbols can prune candidates throughout.
//! * The required rows left must be whitelisted.
//!
//! Like all solver code here this is only to generate proof inputs.

use super::*;
use crate::band_claims::{Atom, Claim, Session};
use crate::joins::Hint;
use crate::relational_algebra::{Bv, Column, Table, Tm};
use crate::relational_rules::{Args, Instance};

const STATION: &str = "Lease.Station";
const CLAIM: &str = "Lease.WL";

impl EdgeData {
    /// Frontier list size (e.g., for estimating cost of enumeration).
    pub fn port_count(&self, epoch: I, spine: I, side: I) -> Option<I> {
        Some(self.frontier.get(epoch)?.1[spine][side].len())
    }
}

/// At E.Has atom, activate positive port constraint.
/// Provided the link's endpoint port is on frontier of epoch e,
/// its normalization is in the whitelist for that spine and side.
///
/// Use with valid spine, side r, epoch e terms already known, atom known
/// to hold, caller rank after frontier stamp, and d.front on the
/// endpoint known in planner (e.g., an unconditional scalar fact).
/// Adds hints to activate and (when guarded-in) scan.
/// To use this to *pin* a port, ensure availability of equalities
/// such as canonicity: port = normalization.
pub fn ports(s: &mut Session, a: Atom, r: Tm, e: Tm) {
    let b = s.call(a, "Lease.arrive", Tm::pack(&[e, r])).atoms[0];
    s.invoke(b);
}

/// Directory for the projections from new contexts to their nearest
/// old ancestor.
pub(super) fn dictionary(_f: &EdgeData, k: &BandData, args: &mut Args) {
    let node = &k.node;
    let es = &node.entries;
    let mut map = BTreeMap::new();
    let mut pairs = vec![];
    let info = Column::from_fn(40, es.len(), |i| {
        let e = &es[i];
        if e.birth == 0 {
            return Bv::zero(40);
        }
        let mut j = i;
        while es[j].birth == e.birth {
            j = es[j].parent.unwrap();
        }
        let pair = (es[j].grp, e.grp, e.t);
        let id = *map.entry(pair).or_insert_with(|| {
            pairs.push(pair);
            pairs.len() - 1
        });
        Bv::new(40, j | id << 24)
    });
    assert!(pairs.len() < 1 << 16);
    let kinds = Column::from_fn(22, pairs.len(), |i| {
        let (g, h, t) = pairs[i];
        Bv::new(22, g | h << 10 | t << 20)
    });
    args.tables.insert("leaseInfo".into(), Table::lit(info));
    args.tables.insert("leaseKinds".into(), Table::lit(kinds));
    args.scalars.insert("leaseBound".into(), Tm::nat(27, pairs.len() << 11));
}

// Table order (high bits first): epoch/spine/side/ctx/frame.
const TOKEN: I = 32;
const WIDTH: I = TOKEN + 35;

fn token(k: Tm) -> Tm {
    k.extract(0, 24).app(k.extract(24, 7)).app(k.extract(31, 1))
}

fn row(k: Tm) -> Tm {
    token(k).app(k.extract(32, 24)).app(k.extract(56, 11))
}

pub(super) fn register<'a>(
    f: &'a EdgeData,
    _k: &'a BandData,
    i: &'a Instance,
    p: &mut Register<'a>,
) {
    if !p.schema().preds.contains_key(STATION) {
        return;
    }
    let mut keys = Column::new(TOKEN);
    let mut rows = Column::new(WIDTH);
    for (e, (_, spines)) in f.frontier.iter().enumerate() {
        for (sp, sides) in spines.iter().enumerate() {
            for (r, ports) in sides.iter().enumerate() {
                let t = Bv::new(TOKEN, e << 8 | sp << 1 | r);
                if p.prev().is_some_and(|prev| !prev.contains(CLAIM, &t)) {
                    continue;
                }
                keys.push(&t);
                let mut ordered = ports.clone();
                ordered.sort_unstable_by_key(|b| (b.i, b.g.0));
                for b in ordered {
                    rows.push(&Bv::pack(&[Bv::new(35, b.i << 11 | b.g.0), t.clone()]));
                }
            }
        }
    }
    let keys = Table::lit(keys);
    let rows = Table::lit(rows);
    let ranks =
        Table::lit(Column::from_fn(RANK_W, f.frontier.len(), |e| Bv::new(RANK_W, f.frontier[e].0)));
    let k = p.schema().key(STATION);
    let ix = Tm::var(TOKEN, 1);

    p.on(STATION, move |s, a| {
        let j = s.cite(a, CLAIM, token(a.key()));
        s.activate(j);
        s.hint(Hint::If(s.query().rules[j].guard));
        s.scan(rows.rank(row(a.key())));
    });
    let empty = keys.n() == 0;
    let claim = Claim {
        pred: STATION.into(),
        ix_w: TOKEN,
        rank: ranks.row(ix.extract(8, 24)),
        priority: 20,
        valid: if empty { Tm::bool(false) } else { keys.has(ix) },
        guard: token(k).eqb(ix),
        effect: rows.has(row(k)),
    };
    p.add(CLAIM, claim, move |s| {
        if empty {
            return;
        }
        let a = s.root();
        let call = s.call(a, "Lease.step", Tm::zero(0));
        let step = *s.query().pos.last().unwrap(); // Step fact
        let parent = call.atoms[0];
        let node = s.project(a, "Lease.node");

        s.scan(keys.rank(s.ix()));
        let e = s.key().extract(0, 24);
        s.hint(Hint::Split(e.eqb(Tm::zero(24))));
        s.invoke(parent); // parent whitelist
        s.hint(Hint::Split(i.scalars["Lease.front"].at(&[e, call.witness.extract(0, 24)])));
        s.scan(node[0].key()); // child context
        // Scan (kind,frame) as a single field for the last join.
        s.scan(
            Tm::postorder([step])
                .into_iter()
                .find_map(|t| match t.node() {
                    crate::relational_algebra::Node::Ult(code, b)
                        if b == i.args.scalars["leaseBound"] =>
                    {
                        Some(code)
                    }
                    _ => None,
                })
                .unwrap(),
        );

        // Filter missing parents via E.Has, then children via N.Has/N.Sym.
        let half = s.project(parent, "Lease.half");
        s.invoke_all(half);
        s.invoke_all(node);
    });
}
