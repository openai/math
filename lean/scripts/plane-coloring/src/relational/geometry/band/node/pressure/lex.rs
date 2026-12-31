//! Further lexicographic pruning, conditioned on a dyad.
//!
//! If pipes p and q occur, they together may ensure a query's answer
//! after turning: either hits (or both hit, p ≠ q, for a twice query).
//! For each turn we walk the context path:
//! * Yes answers we must preserve. Turns in K at this stage preserve
//!   these automatically. As in `rotate`, can also guarantee preservation
//!   by another marker. Otherwise we can continue conditioned on p and q
//!   providing the yes-witnesses; append this request.
//! * No answer. Ban dyads which would respond yes while meeting all earlier
//!   requests. Only bother when the list of requests is nonempty
//!   (`rotate` targets cases without requests).
//!
//! Record which yes answers the markers cover, reserving space for the prefix argument. Each
//! subsequent dyad loss identifies a no query and a turn.
use super::*;

pub(super) fn prune(v: &mut VVert, e: &[Entry], log: &mut Local) {
    // Skip terminal yes queries (no more no answers).
    let mut history: Vec<_> =
        path(e, v.ctx).take_while(|&j| e[j].parent.is_some()).skip_while(|&j| e[j].yes).collect();
    if history.is_empty() {
        return;
    }
    let through = &e[history[0]].sym;
    history.reverse();
    let dom = v.dom();
    let covers: Vec<_> = v.marks.iter().map(|&j| (j, e[j].mask.and(&dom))).collect();

    let mut ed = Edit::new(v);
    let stamp = log.clock.tick();
    log.clock.tick();
    let mut reqs = vec![];
    let mut credits = vec![];
    for &g in &ty(v.t).sym {
        if through.contains(&g) {
            continue;
        }
        let payload = |m: I| m as u64 | ((g.0 as u64) << 24);
        let perm = &ty(v.t).perm[g.0];
        reqs.clear();
        credits.clear();
        for &m in &history {
            let ask = &e[m];
            if ask.yes && ask.sym.contains(&g) {
                continue;
            }
            if !ask.yes && reqs.is_empty() {
                continue;
            }
            let hit: Mask = v.a.ps.iter().copied().filter(|&p| ask.mask.get(perm[p])).collect();

            if ask.yes {
                if !hit.any() {
                    break;
                }
                if let Some(&(j, _)) =
                    covers.iter().find(|&&(j, ref s)| (!ask.twice || e[j].twice) && subset(s, &hit))
                {
                    credits.push((m, j));
                } else {
                    reqs.push((ask.twice, hit));
                }
                continue;
            }

            // Candidate dyads hitting this no query. p contributes a hit;
            // intersect pipe masks to find possible partners.
            let mut k = None;
            let mut loss = false;
            'pipe: for p in hit.iter() {
                if !ed.live(p) {
                    continue;
                }
                let mut other = dom;
                if ask.twice {
                    other = hit;
                    other.del(p);
                }
                for &(twice, ref mask) in &reqs {
                    if twice {
                        if !mask.get(p) {
                            continue 'pipe;
                        }
                        other.cut(mask);
                        other.del(p);
                    } else if !mask.get(p) {
                        other.cut(mask);
                    }
                }
                for q in other.iter() {
                    let reason = *k.get_or_insert_with(|| ed.propose(LEX, payload(m)));
                    loss |= ed.lose(p, q, !0, reason);
                }
            }

            if loss {
                for (n, j) in credits.drain(..) {
                    log.batch(stamp, LEX_YES, payload(n), &[small(j)]);
                }
            }
        }
    }
    ed.commit(v, log);
}
