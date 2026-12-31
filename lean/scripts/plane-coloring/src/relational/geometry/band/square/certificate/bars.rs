//! Domain checks and cached projection negatives.

use super::*;

/// For each square and corner we can fire every incident projection
/// (including for multiple orientations of the same edge).
///
/// This table proposes plays consisting of bar id + side bit.
/// Pad missing slots by arbitrary subsequent entries; all calls have
/// guards checked by the projection rule itself.
#[derive(Clone, Copy)]
pub(super) struct Slots {
    count: usize,
    offsets: Table,
    plays: Table,
}

impl Slots {
    pub fn empty() -> Self {
        Slots {
            count: 0,
            offsets: Table::lit(Column::new(0)),
            plays: Table::lit(Column::new(BAR + 1)),
        }
    }

    pub fn compute() -> Self {
        let mut count = 0;
        let mut plays = Column::new(BAR + 1);
        let mut offsets = vec![];
        for sq in 0..source().sel.len() {
            for i in 0..4 {
                let off = plays.len();
                offsets.push(off);
                for arc in incidences(sq) {
                    for r in 0..2 {
                        if arc.u[r] == i {
                            plays.push(&Bv::new(BAR + 1, arc.bar[0] | (r << BAR)));
                        }
                    }
                }
                count = count.max(plays.len() - off);
            }
        }
        let w = bits(plays.len());
        Slots {
            count,
            offsets: Table::lit(Column::from_fn(w, offsets.len(), |i| Bv::new(w, offsets[i]))),
            plays: Table::lit(plays),
        }
    }

    fn play(self, key: Tm, slot: usize) -> Tm {
        let f = Fields(key);
        let offset = self.offsets.row(Tm::pack(&[f.i(), f.sq()]));
        if slot == 0 {
            self.plays.row(offset)
        } else {
            self.plays.row(offset.add(Tm::nat(offset.w(), slot)))
        }
    }
}

const ONE_BAD: &str = "Sq.One.bad";
const TWO_BAD: &str = "Sq.Two.bad";
const MEMO_PRIORITY: u32 = 2100;

pub(super) fn register(pack: &mut Pack, slots: Slots) {
    pack.memo(ONE_BAD, ONE, MEMO_PRIORITY, move |s| {
        let any = s.project(s.root(), "Sq.one_any")[0];
        let a = s.root();
        s.cite_ledger(any, ANY);
        s.cite_ledger(a, ONE);
        for i in 0..slots.count {
            let play = slots.play(s.key(), i);
            let sym = s.call(s.root(), "Sq.one_bar", play).atoms[0];
            edge_negative(s, sym);
        }
    });

    pack.memo(TWO_BAD, TWO, MEMO_PRIORITY + 1, move |s| {
        let a = s.root();
        for b in s.project(a, "Sq.two_one") {
            s.memo(b, ONE_BAD);
        }
        s.cite_ledger(a, TWO);
        let reversed = s.project(a, "Sq.two_swap")[0];
        s.cite_ledger(reversed, TWO);
        for i in 0..slots.count {
            let play = slots.play(a.key(), i);
            for want in [false, true] {
                let sym = s.call(a, "Sq.two_bar", Tm::bool(want).app(play)).atoms[0];
                edge_negative(s, sym);
            }
        }
    });

    // Try a square ban before more specific blockers.
    pack.weight.insert(ANY.into(), -3);
    // Try endpoint or edge projection before asking for these direct,
    // potentially expensive edit bans.
    pack.weight.insert(ONE.into(), 1000);
    pack.weight.insert(TWO.into(), 1000);
}

/// A corner bit can be absent due to H projections or a specific edit.
/// For a dead square, caller cites Any directly as well.
pub(super) fn refute_one(s: &mut Session, a: Atom) {
    s.invoke(a);
    s.memo(a, ONE_BAD);
}

/// As above, but need a positive constraint bounding the port domain.
/// At an active corner we can play the first bar, obtain a canonical
/// edge port whitelist, and recover the square port from it.
pub(super) fn cover_one(s: &mut Session, a: Atom, slots: Slots) {
    cover(s, a, slots.play(a.key(), 0))
}

pub(super) fn cover(s: &mut Session, a: Atom, play: Tm) {
    refute_one(s, a);
    for rule in s.call(a, "Sq.one_inverse", play).guarded {
        s.activate(rule);
    }
    let sym = s.call(a, "Sq.one_bar", play).atoms[0];
    let has = s.project(sym, "E.sym_facts")[0];
    edge::ports(s, has, play.extract(BAR, 1), Fields(a.key()).epoch());
}
