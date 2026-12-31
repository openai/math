//! Extract shortcut lemmas for sharing.

use crate::sat::optimizer::{build::Build, db::*};

/// Look at a single RUP proof. Each propagation has a reason clause
///
///    (p ∨ F)
///
/// with output literal p and a frontier F of literals already false by
/// assumption or previous propagation. We can resolve out literals of F
/// using the clauses that justified them. This gives another reason of
/// the same form (same output), possibly shortcutting parts of the proof.
/// Repeat within and across proofs and we may get significant sharing.
///
/// Substitute small reasons first. E.g., a unit fact is used to strengthen
/// a clause; a chain of binary clauses may be shortcut. A shortcut can in
/// turn be used for substitutions. Ignore the final conflict propagation
/// (a little different, in particular for goals).
///
/// Greedy; follow with `inline` to trim low-reuse shortcuts.
pub fn run(d: Db, width: u32) -> Db {
    assert!(width <= 2);
    let mut b = Build::start(&d);

    let mut reason = vec![NONE; d.nl()]; // indexed by false literal
    let mut c = vec![];
    let mut s = vec![];
    let mut shortcut = vec![];
    let mut steps = vec![];

    for i in d.ids() {
        if d.kind(i) != Kind::Learned {
            b.base(&d, i);
            continue;
        }

        // First get a strict proof over earlier lemmas.
        c.clear();
        c.extend_from_slice(d.lits(i));
        s.clear();
        s.extend(d.proof(i).iter().map(|&(j, p)| (b.id(j), p)));
        b.replay.reduce(&b.d, &mut c, &mut s);

        // Make substitutions.
        for &l in &c {
            reason[l as usize] = NONE;
        }
        for (j, p) in &mut s {
            let p = *p;
            if p == NONE {
                break;
            }

            for limit in 1..=width + 1 {
                shortcut.clear();
                steps.clear();
                for &l in b.d.lits(*j) {
                    let a = if l == p { NONE } else { reason[l as usize] };
                    if a != NONE && b.d.width(a) <= limit {
                        // Substitute for l.
                        steps.push((a, l ^ 1));
                        for &x in b.d.lits(a) {
                            if x != l ^ 1 {
                                shortcut.push(x);
                            }
                        }
                    } else {
                        shortcut.push(l);
                    }
                }
                if !steps.is_empty() {
                    normalize(&mut shortcut);
                    steps.push((*j, NONE));
                    // Proof: shortcut has p and the untouched / substituted
                    // frontier literals. Under its negation we can falsify
                    // each substituted l by the corresponding a (if already
                    // false, replay skips this). Then conflict using j.
                    *j = b.emit(&mut shortcut, &mut steps);
                }
            }

            reason[(p ^ 1) as usize] = *j;
        }

        let j = b.emit(&mut c, &mut s);
        b.new[i as usize] = j;
    }
    b.finish(d)
}
