use super::*;
use std::io::{Read, Write};

dump_impl!(Logs, skip, rows, tasks, counts, rwl, root);
dump_impl!(Log, key, rank, payload);
dump_impl!(boundary::Task, job, key, base, inputs, sels);

impl Dump for boundary::Sel<Bv> {
    fn dump(&self, w: &mut impl Write) {
        match self {
            Self::Mark(x) => {
                0u8.dump(w);
                x.dump(w);
            }
            Self::Note(x, y, z) => {
                1u8.dump(w);
                x.dump(w);
                y.dump(w);
                z.dump(w);
            }
            Self::Side(x, y, z) => {
                2u8.dump(w);
                x.dump(w);
                y.dump(w);
                z.dump(w);
            }
        }
    }

    fn undump(r: &mut impl Read) -> Self {
        match u8::undump(r) {
            0 => Self::Mark(Bv::undump(r)),
            1 => Self::Note(Bv::undump(r), Bv::undump(r), Bv::undump(r)),
            2 => Self::Side(Bv::undump(r), Bv::undump(r), Bv::undump(r)),
            _ => panic!(),
        }
    }
}

use self::Why::*;

impl Dump for Why {
    fn dump(&self, w: &mut impl Write) {
        format!("{self:?}").dump(w)
    }

    fn undump(r: &mut impl Read) -> Self {
        let s = String::undump(r);
        for why in [
            HasMark,
            SymEmpty,
            SymDiag,
            SymReach,
            SymNote,
            SymMark,
            PairSym,
            PairReach,
            PairNote,
            PairSwap,
            BeatRot,
            BeatEmpty,
            BeatPort,
            BeatPin,
            BeatSeed,
            BeatEdge,
            BeatMark,
            NoteSymbols,
            NoteArcs,
            SReach,
            PReach,
            PairJL,
            PairJR,
            JReach,
        ]
        .into_iter()
        .chain(Pred::PRIOR.map(Prior))
        {
            if s == format!("{why:?}") {
                return why;
            }
        }
        panic!("unknown angular reason {s}")
    }
}
