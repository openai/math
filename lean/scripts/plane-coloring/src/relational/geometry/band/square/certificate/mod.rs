//! Explanations for square-based propagation.
//!
//! Logs record square deaths and vote losses. The former propagate into
//! the Sq.Any ledger; the latter into E.Sym. All propagated negatives
//! are certified via the two directions of the bar challenges.
//!
//! Board snapshots additionally offer certified whitelists for
//! downstream analyses. These can be invoked at any later stamp.
//! Board edits use the Sq.Any/One/Two ledgers for new explicit bans.

use super::solve::{Deaths, History, encode, incidences};
use super::*;
use crate::band_claims::{Atom, Ledger, Pack, Session};
use crate::relational_algebra::{Bv, Column, Table, Tm, bits};

mod bars;
mod turn;
pub(super) use turn::dictionary;
mod reason;
mod whitelist;

pub use whitelist::{use_next, use_one};

// Codec widths.
const SQ: usize = 18;
const EPOCH: usize = 24;
const IX: usize = 2;
const PORT: usize = 35;
const BAR: usize = 20;

const ANY: &str = "Sq.Any";
const ONE: &str = "Sq.One";
const TWO: &str = "Sq.Two";
const EDGE: &str = "E.Sym";

/// Fields of a One or Two key.
#[derive(Clone, Copy)]
struct Fields(Tm);
impl Fields {
    const fn one() -> usize {
        EPOCH + SQ + IX + PORT
    }
    const fn two() -> usize {
        Self::one() + IX + PORT
    }

    fn epoch(self) -> Tm {
        self.0.extract(0, EPOCH)
    }
    fn sq(self) -> Tm {
        self.0.extract(EPOCH, SQ)
    }
    fn i(self) -> Tm {
        self.0.extract(EPOCH + SQ, IX)
    }
    fn p(self) -> Tm {
        self.0.extract(Self::one() - PORT, PORT)
    }
    fn j(self) -> Tm {
        self.0.extract(Self::one(), IX)
    }
    fn q(self) -> Tm {
        self.0.extract(Self::two() - PORT, PORT)
    }
}

pub(super) fn register<'a>(
    pack: &mut Pack<'a>,
    history: &'a History,
    edge: bool,
    leases: Option<&EdgeData>,
) {
    for (pred, width) in [(ANY, SQ), (ONE, Fields::one()), (TWO, Fields::two())] {
        pack.ledger(pred, Ledger::exact(pred, width));
    }
    pack.project("Sq.any_valid");

    let slots = if history.opens.is_empty() && history.votes.is_empty() {
        Slots::empty() // tests without squares
    } else {
        Slots::compute()
    };
    bars::register(pack, slots);
    whitelist::register(pack, history, slots);
    reason::deaths(pack, history, leases);
    if edge {
        reason::votes(pack, history);
    }
}

use bars::{Slots, cover_one, refute_one};

/// Use edge hooks via their memoized negative interface.
fn edge_negative(s: &mut Session, a: Atom) {
    if s.pack().has_ledger(EDGE) {
        s.memo(a, "E.MemoSym");
    }
}
