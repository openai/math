use super::*;
use crate::relational_algebra::{Bv, Column, Table};

impl BandComponent for EdgeData {
    fn load(dir: &Path) -> Self {
        let path = dir.join("edge");
        if path.exists() { Self::read_dump(path) } else { Self::default() }
    }

    fn dictionary(&self, k: &BandData, args: &mut crate::relational_rules::Args) {
        let data = Column::from_fn(16, self.wants.len(), |j| Bv::new(16, self.wants[j] as I));
        args.tables.insert("wantsTable".into(), Table::lit(data));
        leases::dictionary(self, k, args);
        disjoint::interval::dictionary(&k.node, args);
    }

    fn register<'a>(
        &'a self,
        k: &'a BandData,
        i: &'a crate::relational_rules::Instance,
        p: &mut Register<'a>,
    ) {
        ledger::register(p, &k.node);
        leases::register(self, k, i, p);
        rlist::register(p, self);
        events::register(p, self, k, i);
        angular::register(p, self, i);
        root::register(p, self, i);
        joint_reachability::register(p, k, i);
        disjoint::opt::install(p, k, self);
    }
}

use crate::band_claims::{Pack, Session};
use crate::relational_algebra::Tm;
mod ledger;

pub(super) const SP: I = 7;
pub(super) const CTX: I = 24;
pub(super) const PORT: I = 35;
pub(super) const ENDS: I = SP + 2 * PORT;
pub(super) const LINK: I = ENDS + 32;
pub(super) const CODE: I = ENDS + 2;
pub(super) const Y: I = 18;

pub(super) const HAS: &str = "E.Has";
pub(super) const SYM: &str = "E.Sym";
pub(super) mod events;
