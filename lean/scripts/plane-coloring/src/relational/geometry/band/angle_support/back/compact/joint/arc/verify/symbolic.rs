//! Purely symbolic failure kind.
//!
//! No lemma facts needed here besides the failure of the Arc condition.
//! In particular we haven't touched the packet cover yet.

use super::*;

/// Prove:
/// * Selected layer is present.
/// * The arc has none of the allowance bits, and none of the
///   allowance masks is marked full.
pub(super) fn cursor(inst: &Instance, c: &Code, b: &Builder, p: &mut Proof) -> Cursor {
    let ix = b.ix();
    let y = b.key().extract(SYM, RAY);
    let z = b.key().extract(SYM + RAY, RAY);
    let g = b.key().extract(SYM + RAY + RAY, GAP);
    let g2 = inst.scalars["E.jgap"].at(&[g]);
    let f = Tm::bool(true);
    let b = Tm::bool(false);
    let [l, r] = [b, f].map(|side| inst.scalars["E.jkey"].at(&[y, z, g, side]));
    let seam = g.eqb(Tm::zero(GAP));

    let bad_f = c.red(ix, f, r).and(seam.or(c.red(ix, f, l).not()));
    let bad_b = c.red(ix, b, l).and(seam.or(c.red(ix, b, r).not()));
    let tl = c.target(ix, false, g, y);

    let kind = bad_f.mux(
        Tm::nat(2, RIGHT),
        bad_b.mux(Tm::nat(2, LEFT), tl.mux(Tm::nat(2, EARLY), Tm::nat(2, LATE))),
    );
    let slots = [c.d.at(y), c.d.at(z)];
    let mode = Mode {
        kind,
        x: c.slot(ix),
        slots,
        gaps: [g, g2],
        left: Code::cells(l),
        right: Code::cells(r),
    };
    let sp = c.sp(ix);
    let key = ix.app(mode.selected());
    let pos = c.ptr(key);
    let row = Row { ix, mode, pos };

    let labels =
        [c.sig(ix, mode.left[0], l), c.sig(ix, mode.right[0], r), c.ray(ix, y), c.ray(ix, z)];

    let has = c.keys.has(key);
    let mut goals = vec![has];
    for (j, label) in labels.into_iter().enumerate() {
        let b = block(label);
        let i = label.resize(BITS);
        let allow = row.allow(c, j);
        goals.push(bit(allow.word(c, b), i).not());

        p.mask_zero(WORD, i);
        p.mask_not(Tm::zero(WORD), i); // ones
        p.mask_not(c.word(allow.ptr, b), i);
    }

    // Split just the logic connecting the chosen kind to the bad
    // arc. In each branch, if the chosen layer were absent it would
    // have pointer zero (i.e. no bits), contradicting the positive.
    // Everything else follows by scalar propagation.
    let conjunction = Tm::all(&goals);
    p.disprove::<()>(conjunction.not(), |p| {
        let finish = |p: &mut Proof| p.disprove(has.not(), |_| Ok(()));

        p.cases(bad_f, |p, v| {
            if v {
                return p.cases(seam, |p, _| finish(p));
            }
            p.cases(bad_b, |p, v| {
                if v {
                    return p.cases(seam, |p, _| finish(p));
                }
                p.cases(tl, |p, _| finish(p))
            })
        })
    })
    .unwrap();
    assert!(p.knows(conjunction));

    for j in 0..4 {
        // In particular these masks aren't marked full.
        p.disprove::<()>(row.allow(c, j).full(), |_| Ok(())).unwrap();
    }
    Cursor { row, rays: [y, z], labels, src: c.edges.rank(Tm::pack(&[z, y, sp])) }
}
