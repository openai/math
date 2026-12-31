//! Replay API for certifying solver results.
//!
//! Each user module calls `angle_support::register(pack,instance,prefix,archive)` during
//! registration, providing an Archive that can reconstruct any of its jobs.
//! A user with multiple types of Setup (different predicates) must register
//! separately for each prefix. One Archive per prefix.
//! Currently support N (Node) and E (Link) prefixes.
//!
//! To invoke the result at `a`: call `angle_support::ban(s,a,prefix,job)` at higher
//! rank than the job's stamp (or same stamp, priority > 0). Job is a 32-bit
//! term. The contract for using this citation:
//! - `a` is a Has, Sym, Pair, or Beat atom for this prefix, and
//! - under the hypotheses of your claim, *if that atom is active*, the
//!   atom key is excluded by the job.
//!
//! E.g., a ledger reason proving a Sym death: log the exact dead key, payload
//! job. Cite on root in that reason.
//!
//! Excluded means: matching context key and outside survivors as returned
//! by `pin`/`node`. For definiteness:
//! - Has excluded iff no surviving symbols.
//! - Sym outside surviving symbols.
//! - Pair via excluded Sym or pair not returned.
//!   Exception: Pair targets on E jobs only supported for newly
//!   deleted pairs at a root relation update; and E inputs exactly
//!   combine root relation with port dyads.
//!   If pin rounds=0, require a symbol excluded.
//! - Beat on enabled track, catalog tune not in surviving (pinned: as in
//!   Echo, at the zone of slot 0 after rotating to representative). Require
//!   Zone value possible and Tune in catalog.
//!
//! Require all Sym/Pair symbols among the inputs. For Pair require
//! well-formed gap according to zones and identity if gap zero. If citing to derive e.g. a whitelist
//! where this conservative requirement would need extra cases, coordinate.
//!
//! Caution: In full retro the synthetic claim looks stronger, banning
//! arbitrary keys! We prune to legit exclusions in compact pack. Don't cite
//! to ban a possibly surviving key, or with possibly mismatched context key,
//! or without an explicit guard if needed.
//!
//! Input contract: default Pack hooks invoked on root suffice (planner.hints
//! as configured, rank earlier than the angular job's reserved range) to
//! ban:
//! - Sym for any symbol outside inputs. Node input includes all Q of type t,
//!   even if not in pair.ps.
//!   *Uniformly*: with symbol a free variable, and constraint it's outside.
//!   Need positive join support to cover universe (or small width).
//! - Pair missing from input (pin: as returned by init, both symbols live
//!   after initial trim, gap with phase relation respecting zone/time
//!   compatibility; node: any missing gap at pipes of this type with
//!   gap valid and gap=0 implying x=y). Assume symmetry at compatible gaps.
//! - N.Beat with catalog tune (enabled track) not in `tunes`/`track`.
//!   For pinned job this is *the N.Beat at the port context*, not the
//!   E.Beat etc. See `Job::Pin.port`.
//! - N.Pair missing from either supplied port's Dyads (with gap
//!   valid and d=0 implying x=y, as in Node case).
//!
//! The agency hooks must INCLUDE generic projections being relied on.
//! E.g., an Edge.Pair hook must project to Sym if needed to justify an input
//! loss. Angular itself does not install any default hooks.
//!
//! Needn't constrain context membership here: check only context keys
//! actually passed, valid or excluded. The externally supplied bans must
//! cover the solver input assumptions, not including later solver steps.
//!
//! Solver inputs must match actual scalar setup data at this context and
//! input symbols. Zones follow stock
//! layer convention (layer 1 second-pin phase when distinct, n=4 in that
//! case else n=2). Slot input IDs unique. Caller marks can omit any bits.
//! At enabled bits, Rust hit should include all geometric hits as determined
//! by Setup params. Hit masks length exactly input symbol count, even when
//! no bits.

use super::*;
use crate::band_claims::{Atom, Pack, Session};
use crate::relational_algebra::{Bv, Tm};

pub(super) const NODE_RESERVE: usize = 64;
pub(super) const PIN_RESERVE: usize = 8192;

impl Clock {
    /// Return stamp for a batch of Pin jobs (or Node jobs). Reserves
    /// PIN_RESERVE ticks for substeps. Call once per batch, not per job.
    pub fn angular(&mut self) -> Stamp {
        self.reserve(PIN_RESERVE) + PIN_RESERVE - 1
    }

    /// Like `angular`, but smaller reserve for Node jobs only.
    pub fn angular_node(&mut self) -> Stamp {
        self.reserve(NODE_RESERVE) + NODE_RESERVE - 1
    }
}

/// Extra data needed only at certification/parsing. All BVs use scalar
/// fields' usual Codec widths/order.
pub enum Job<'a> {
    Node(Node<'a>),
    Pin {
        input: Pin<'a>,
        init: Box<dyn FnOnce(&[usize]) -> Relation + 'a>,
        /// None if no pin B. Else Setup.pins (gap A→B).
        pins: Option<usize>,
        /// Symbol at each input index (on demand).
        symbol: Box<dyn Fn(usize) -> Bv + 'a>,
        /// For each endpoint, port node Context ID as in dictionary
        /// and its pair info (all in the given port frame). Need
        /// rules E.pair_port and E.Beat.node.
        port: Box<dyn Fn(usize) -> (usize, &'a Dyads) + 'a>,
    },
}
pub struct Replay<'a> {
    pub key: Bv,
    pub job: Job<'a>,
    /// Solver mark bit index → Setup mark. Called only on enabled bits.
    pub mark: Box<dyn Fn(usize) -> Bv + 'a>,
}

/// `replay`, `root_pair`, and `root_death` called on worker threads; no
/// dependence on thread-local state. One replay at a time per job.
pub trait Archive: Sync {
    /// For E, compact only: register an adjacency whitelist E.JWL
    /// with the same format as E.AWL. Effective in indicated closed
    /// rank range per spine (require RWL demand through end of range):
    /// prunes by ray deaths and demanded root bans, through that end.
    fn jwl<'a>(
        &self,
        _p: &mut Pack<'a>,
        _i: &'a crate::relational_rules::Instance,
        _windows: &[Option<(Stamp, Stamp)>],
    ) -> (crate::relational_algebra::Table, crate::relational_algebra::Table) {
        unreachable!()
    }

    /// Root-pair loss stamp, for E replay. As with `death`, assumed a
    /// property of this solver log (driver uses one per process).
    fn root_death(&self, _x: usize, _d: usize, _y: usize) -> Option<Stamp> {
        unreachable!()
    }

    /// For E, return ray death table (E.RWL).
    fn death(&self) -> Option<crate::relational_algebra::Table> {
        None
    }

    /// Number of jobs; indexed by u32.
    fn len(&self) -> usize;

    /// The stamp assigned to the job by `Clock::angular` or `Clock::angular_node`.
    fn stamp(&self, job: u32) -> Stamp;

    /// Run callback once per job in the list, in order. Jobs strictly
    /// increasing and all of one stamp. Can be called repeatedly.
    fn replay(&self, jobs: &[u32], callback: &mut dyn FnMut(u32, Replay));
}

/// Archive registration entry point.
pub fn register<'a>(
    pack: &mut Pack<'a>,
    instance: &'a crate::relational_rules::Instance,
    prefix: &str,
    archive: Box<dyn Archive + 'a>,
) {
    back::register(pack, instance, prefix, archive)
}

/// Cite synthetic target claim. See module docs.
pub fn ban(s: &mut Session, a: Atom, prefix: &str, job: Tm) {
    back::ban(s, a, prefix, job)
}
