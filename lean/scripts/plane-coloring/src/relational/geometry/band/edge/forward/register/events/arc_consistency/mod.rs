//! Derive the bans for arc consistency on the support graph.
//!
//! Each explicit E.Sym loss challenges for another ray on the same
//! edge. We need to refute each candidate response ray AND relative
//! gap. This is costly primarily due to high fanout; for some spines
//! the unconditioned set of rays is very large and every challenge
//! could need examination of many possibilities.

use super::*;
use crate::relational_algebra::Program;
use crate::relational_rules::Instance;

const LOSS: &str = "E.loss.Arc";
const MODE: I = 3;
const PKEY: I = MODE + CTX + GAP;
const IDX: I = 10;

// Negative memos used to refute responses not dispatched by statics.
const NEG: &str = "E.MemoSym";
const HALF: [&str; 2] = ["E.Half0", "E.Half1"];
const DYAD: &str = "N.MemoPair";
const NODE: &str = "N.MemoSym";
const COARSE: &str = "E.RootMemo";

fn play(n: Need) -> I {
    let n = n as I;
    if n < 12 {
        n << (MODE + CTX)
    } else if n < 14 {
        2 + (n & 1)
    } else if n < 16 {
        1
    } else {
        4 + (n & 1) + (((n - 16) / 2) << MODE)
    }
}

mod proof;
mod retro;

pub(super) fn arcs<'a>(p: &mut Pack<'a>, f: &'a EdgeData, i: &Instance) {
    // Coarsening Pair to the root slice allows banning a (x,y,δ)
    // across many Link contexts. This optional hook supplies losses
    // of a persistent root relation.
    p.memo(COARSE, "E.Pair", 101, |s| s.invoke_at(s.root(), "E.RootBan"));

    if p.prev().is_none() {
        retro::register(p, i);
    }
    let prove = proof::handler(p, Syntax::new(i));

    record(
        p,
        SYM,
        "Arc",
        (CODE + Y, PKEY),
        move |emit| {
            for t in &f.tape {
                for &(k, s, ref losses) in &t.arc {
                    for &(x, n) in losses {
                        emit(sym(k, x), s, play(n));
                    }
                }
            }
        },
        prove,
    );
}

#[derive(Clone, Copy)]
// Some terms determined by the loss's ledger index.
struct Attr {
    k: Tm,
    x: Tm,
    mode: Tm,
    enabled: Tm,
    twice: Tm,
    query: Tm,
}
struct Syntax(HashMap<String, Tm>);

impl Syntax {
    fn new(i: &Instance) -> Self {
        Self(
            i.scalars
                .iter()
                .filter_map(|(k, v)| k.strip_prefix("AC.").map(|k| (k.to_string(), v.body)))
                .collect(),
        )
    }
    fn app(&self, k: &str, args: &[Tm]) -> Tm {
        crate::band_claims::sub(args)(self.0[k])
    }

    fn attr(&self, kx: Tm, t: Tm) -> Attr {
        let k = kx.resize(LINK);
        let x = kx.extract(LINK, Y);
        let mode = t.resize(MODE);
        let mark = t.extract(MODE, CTX);
        let z = t.extract(MODE + CTX, GAP);
        Attr {
            k,
            x,
            mode,
            query: self.app("query", &[mode, k, x, mark, z]),
            twice: self.app("twice", &[mode, mark]),
            enabled: self.app("enabled", &[mode, k, mark, z]),
        }
    }
}
