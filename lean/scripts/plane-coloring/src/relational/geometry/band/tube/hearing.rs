//! Hearing: using shots to challenge a ray y in one row (H or J).
//!
//! Choose a compulsory request as anchor. Some ray x satisfying the
//! request must also occur on the edge. But x itself implies a square,
//! with this edge as one bar and x the base ray. If we ran beam search
//! there, y must be projected from an allowed shot on a surviving beam.
//! Require the row's ports agree with this beam.
//!
//! Thus *some* such square and beam for *some* qualifying x must give
//! this vote for y. Skip this test if any possible anchor x could come
//! from an unanalyzed square.
//!
//! Collect votes while solving jobs; only apply test **after** the SQ vote
//! (so anchor candidates already restricted by it).

use super::*;
use std::sync::Mutex;

#[derive(Default)]
pub struct Inbox {
    // (kind,row) → base → votes
    votes: Mutex<HashMap<(I, I), HashMap<I, Bits>>>,
}

/// Send positive votes to beam-related J,H rows
pub fn send(inbox: &[Inbox], g: &Grid, v: &beams::Votes) {
    if !v.full {
        return;
    }
    for i in 0..4 {
        for (k, &h) in g.w.arc[i].iter().enumerate() {
            let id = g.d.arcs()[h].id;
            let t = &g.d.rows[h];
            let n = g.s.lanes[&id].ids.len();
            let mut incoming = vec![];
            for (p, m) in &v.bar[i] {
                let mut ys = Bits::new(n);
                for x in m.iter() {
                    ys.add(g.w.via[h][x] as I);
                }
                let j = g.bar[i][p].rows[k];
                let [a, b] = swap(*p, t.swap);
                let rows = [t.h[0][a] as I, t.h[1][b] as I, j];
                incoming.push((rows, ys));
            }
            let mut votes = inbox[id].votes.lock().unwrap();
            for (rows, ys) in incoming {
                for (kind, row) in rows.into_iter().enumerate() {
                    votes
                        .entry((kind, row))
                        .or_default()
                        .entry(t.pin.x)
                        .or_insert_with(|| Bits::new(n))
                        .or(&ys);
                }
            }
        }
    }
}

/// Compute rays compromised by some unanalyzed square. `full` true
/// means analyzed (or dead by opening).
pub fn skip(n: &Net, full: &[bool]) -> Vec<Bits> {
    let mut m: Vec<_> = n.ls.iter().map(|l| Bits::new(l.ids.len())).collect();
    for &sq in &n.sq {
        if !full[sq] {
            for a in square::solve::incidences(sq) {
                if let Ok(i) = n.ls[a.id].ids.binary_search(&a.ray) {
                    m[a.id].add(i);
                }
            }
        }
    }
    m
}

/// Log row losses grouped by reason, with positive anchor candidates
pub struct Loss {
    pub kind: I,
    pub row: I,
    pub batches: Vec<Batch>,
}
dump_impl!(Loss, kind, row, batches);

pub struct Batch {
    pub marker: Option<(I, I)>, // None for gate; else (side, mark id)
    pub candidates: Vec<u32>,   // ray indices local
    pub ban: Vec<u32>,
}
dump_impl!(Batch, marker, candidates, ban);

fn test(
    vs: &[VVert],
    rays: &[Ray],
    mask: &mut Bits,
    ports: &[(I, Port)],
    gate: Option<&Bits>,
    votes: &HashMap<I, Bits>,
    skip: &Bits,
) -> Vec<Batch> {
    let mut needs = vec![];
    for &(r, p) in ports {
        let v = &vs[p.i];
        let f = &ty(v.t).perm[p.g.0];
        let off = needs.len();
        needs.extend(v.marks.iter().map(|&m| (Some((r, m)), vec![])));
        for x in mask.iter() {
            for k in bits(v.dot[f[rays[x].q[r]]] as u64) {
                needs[off + k].1.push(x);
            }
        }
    }
    if let Some(g) = gate {
        needs.push((None, mask.iter().filter(|&x| g.get(x)).collect()));
    }
    needs.sort_by_key(|(_, xs)| xs.len());

    let mut ok = Bits::new(rays.len());
    let mut batches = vec![];
    for (marker, xs) in needs {
        // skip empty (prefer direct row impossibility criterion)
        if xs.is_empty() || xs.iter().any(|x| skip.get(*x) || !votes.contains_key(x)) {
            continue;
        }
        ok.clear();
        for x in &xs {
            ok.or(&votes[x]);
        }
        let mut ban = vec![];
        for (i, (a, b)) in mask.0.iter_mut().zip(&ok.0).enumerate() {
            for j in bits(*a & !*b) {
                ban.push(small(i * 64 + j));
            }
            *a &= b;
        }
        if !ban.is_empty() {
            batches.push(Batch { marker, candidates: xs.into_iter().map(small).collect(), ban });
        }
    }
    batches
}

/// Apply on one lane
pub fn apply(vs: &[VVert], l: &mut LaneX, inbox: Inbox, skip: &Bits) -> Vec<Loss> {
    let mut items: Vec<_> = inbox.votes.into_inner().unwrap().into_iter().collect();
    items.sort_unstable_by_key(|x| x.0);
    items
        .into_iter()
        .filter_map(|((kind, row), votes)| {
            let batches = if kind == 2 {
                let j = l.join.as_mut().unwrap();
                let (p, m) = &mut j.rows[row];
                test(vs, &l.rays, m, &[(0, p[0]), (1, p[1])], j.want.as_ref(), &votes, skip)
            } else {
                let (p, m) = &mut l.half[kind][row];
                test(vs, &l.rays, m, &[(kind, *p)], None, &votes, skip)
            };
            (!batches.is_empty()).then_some(Loss { kind, row, batches })
        })
        .collect()
}
