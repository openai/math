//! For each lemma, collect its callers before the probe pass.

use crate::sat::optimizer::db::*;

/// To shorten a derivation of `L`, use the assumptions that are present at every use of `L`.
///
/// The inherited false literals must already be false *before* the call.
/// This ensures replay in each caller still works with the old assumptions:
/// re-proving any number of lemmas leaves this replay as a fallback.
fn relax(d: &Db) -> Vec<Vec<Lit>> {
    let mut out = vec![vec![]; d.n()];
    let mut init = vec![false; d.n()];
    for q in &d.queries {
        init[q.cl as usize] = true;
    } // no extras

    let mut ctx = vec![];
    let mut present = vec![NONE; d.nl()];
    let mut seen = vec![NONE; d.nl()];

    for i in d.ids() {
        if d.proof(i).is_empty() {
            continue;
        }
        ctx.clear();
        for &l in d.lits(i) {
            present[l as usize] = i;
            ctx.push(l);
        }

        for &(j, p) in d.proof(i) {
            if d.kind(j) == Kind::Learned {
                let xs = &mut out[j as usize];
                if init[j as usize] {
                    xs.retain(|&l| present[l as usize] == i);
                } else {
                    init[j as usize] = true;

                    // Take up to limit, besides the lemma literals. Prefer
                    // variables also occurring in lemma proof.
                    let limit = (2 * d.proof(j).len()).min(192);
                    for &l in d.lits(j) {
                        seen[l as usize] = j;
                    }
                    let vars = d
                        .proof(j)
                        .iter()
                        .map(|&(_, q)| q)
                        .take_while(|&q| q != NONE)
                        .flat_map(|q| [q, q ^ 1])
                        .filter(|&l| present[l as usize] == i);
                    for l in vars.chain(ctx.iter().copied()) {
                        if seen[l as usize] != j {
                            seen[l as usize] = j;
                            xs.push(l);
                            if xs.len() == limit {
                                break;
                            }
                        }
                    }
                }
            }
            if p != NONE {
                present[(p ^ 1) as usize] = i;
                ctx.push(p ^ 1);
            }
        }
    }
    out
}

/// Available assumptions: the lemma literals AND extras.
/// Assign heuristic prices for using them in the Local proof search.
pub struct Context {
    pub extras: Box<[Lit]>,
    pub uses: u32,
    /// Assumption prices for lemma literals, in order
    pub prices: Box<[u32]>,
}

impl Context {
    /// Base price counts increase in lemma width at definition (with
    /// weight 2) and all uses.
    pub fn fee(&self) -> u32 {
        self.uses.saturating_add(2)
    }
}

/// Besides base price, charge estimated external cost to supply the
/// assumption (= have this literal already false). High external price:
/// prefer to avoid needing that literal; maybe we can save the work in all
/// the callers! Rough heuristic on old proofs.
pub fn contexts(d: &Db) -> Vec<Context> {
    let mut out: Vec<_> = relax(d)
        .into_iter()
        .map(|extras| Context {
            extras: extras.into_boxed_slice(),
            uses: 0,
            prices: Box::default(),
        })
        .collect();

    let mut bump = |j: Id| {
        let ctx = &mut out[j as usize];
        ctx.uses = ctx.uses.saturating_add(1);
    };
    for q in &d.queries {
        bump(q.cl);
    }
    for i in d.ids() {
        for &(j, _) in d.proof(i) {
            bump(j);
        }
    }
    for i in d.ids().filter(|&i| d.kind(i) == Kind::Learned) {
        let ctx = &mut out[i as usize];
        ctx.prices = vec![ctx.fee(); d.lits(i).len()].into_boxed_slice();
    }

    // Reverse sweep to pass costs from caller to callee. Within a proof we
    // distribute cost of each fact (assumption price, or step width plus
    // prerequisite charges) over its consumers. Also charge each reason
    // clause literal that same share for being consumed here (not if
    // serving as output). Clamp to avoid too-large accumulated charges.
    // No such external cost for extras, since already supplied!
    let mut count = vec![0u32; d.nl()];
    let mut share = vec![0u32; d.nl()];
    let split = |cost: u32, n: u32| (cost / n).min(192);

    for i in d.ids().rev() {
        if d.proof(i).is_empty() {
            continue;
        }

        for &l in d.lits(i) {
            count[l as usize] = 0;
        }
        for &(j, p) in d.proof(i) {
            for &l in d.lits(j) {
                if l != p {
                    count[l as usize] += 1;
                }
            }
            if p != NONE {
                count[(p ^ 1) as usize] = 0;
            }
        }

        for (&l, &cost) in d.lits(i).iter().zip(out[i as usize].prices.iter()) {
            share[l as usize] = split(cost, count[l as usize]);
        }
        for &(j, p) in d.proof(i) {
            let mut cost = d.width(j);
            for (k, &l) in d.lits(j).iter().enumerate() {
                if l == p {
                    continue;
                }
                let fee = share[l as usize];
                cost = cost.saturating_add(fee);
                if let Some(price) = out[j as usize].prices.get_mut(k) {
                    *price = price.saturating_add(fee);
                }
            }
            if p != NONE {
                share[(p ^ 1) as usize] = split(cost, count[(p ^ 1) as usize]);
            }
        }
    }

    out
}
