//! Collect distinct losses to cite on edge atoms.

use super::*;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Call {
    pinned: bool,
    y: I,
    pin: I,
    token: I,
}

impl Loss {
    fn add(self, p: &mut Register, link: Table) {
        let ix = Tm::var(self.y.bits(), 1);
        let pinned = self.pinned.row(ix);
        let key = Tm::var(LINK + PIN + RAY, 0);
        let guard = Tm::all(&[
            key.extract(0, LINK).eqb(link.row(self.token.row(ix))),
            implies(pinned, key.extract(LINK, PIN).eqb(self.pin.row(ix))),
            key.extract(LINK + PIN, RAY).eqb(self.y.row(ix)),
        ]);
        p.add(
            LOSS,
            Claim {
                pred: "E.Pair".into(),
                ix_w: ix.w(),
                valid: ix.below(self.y.n()),
                guard,
                effect: Tm::bool(false),
                rank: self.rank.row(ix),
                priority: 1,
            },
            move |s| {
                s.hint(crate::joins::Hint::Split(pinned));
                s.scan(ix);

                // Facts include zero-gap collision. Also try the
                // static dyad test at each endpoint.
                let y = s.project(s.root(), "E.pair_facts")[1];
                for r in [false, true] {
                    s.call(s.root(), "E.pair_port", Tm::bool(r));
                }
                // Otherwise, previous memoized bans.
                s.memo(y, "E.MemoSym");
                s.memo(s.root(), "E.RootMemo");
            },
        );
    }
}

pub(super) fn install<'a>(
    groups: Entries<'a>,
    p: &mut Register<'a>,
    plan: &Plan,
) -> BandComponent<'a> {
    let tokens = groups.token.data();
    let pins = groups.pin.data();
    let (calls, ids) = grouped(&plan.rows, |r| {
        let pinned = plan.pg[r.pg].p == [None; 2];
        Call {
            pinned,
            y: plan.sg[r.sg].y,
            pin: if pinned { pins.get(r.sg).to_usize() } else { 0 },
            token: tokens.get(r.pg).to_usize(),
        }
    });

    eprintln!(
        "tube bridge rows {}, pg {} sg {}, links {}, neg {} pinned {}",
        ids.len(),
        plan.pg.len(),
        plan.sg.len(),
        groups.link.n(),
        calls.len(),
        calls.iter().filter(|c| c.pinned).count()
    );

    let mut rank = vec![I::MAX; calls.len()];
    for (&i, r) in ids.iter().zip(&plan.rows) {
        rank[i] = rank[i].min(r.open + 2);
    }

    let prior = tab(&ids, crate::relational_algebra::bits(calls.len()), |i| *i);
    let loss = Loss {
        token: tab(&calls, tokens.w(), |c| c.token),
        y: tab(&calls, RAY, |c| c.y),
        pinned: tab(&calls, 1, |c| c.pinned as I),
        pin: tab(&calls, PIN, |c| c.pin),
        rank: tab(&rank, RANK_W, |r| *r),
    };
    loss.add(p, groups.link);
    BandComponent { groups, loss, prior }
}
