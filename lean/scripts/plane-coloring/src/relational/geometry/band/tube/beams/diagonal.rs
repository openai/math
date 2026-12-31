//! Diagonal variant of the cycle solver (`S:d`).
//!
//! Cut at two opposite corners, fixing their ports. Each side chooses
//! its middle port; relax compatibility between these two choices,
//! testing coverage separately on each side.
//!
//! For hearing we vote for a target ray on one arc if compatible with
//! both sides, without requiring that one shot works on both sides.
//! Feedback masks can be rounded up if the bar has multiple arcs.
//!
//! All genuine beams of the ordinary static solver remain candidates
//! under the relaxation. This is a cheaper warm-up move; its use does
//! not change any proof obligation or certificate format.

use super::*;

/// A surviving path with its shot mask
struct Triple {
    ports: [I; 3],
    mask: Bits,
}

/// Two-step paths grouped by diagonal endpoints. The other side
/// uses the reverse diagonal.
fn side(p: &Paths, i: I) -> BTreeMap<(I, I), Vec<I>> {
    let mut lists = BTreeMap::<_, Vec<I>>::new();
    for (a, bs) in p.list[i].iter().enumerate() {
        for &b in bs {
            for &c in &p.list[succ(i)][b] {
                lists.entry((a, c)).or_default().push(b);
            }
        }
    }
    lists
}

fn eligible(g: &Grid, s: &mut Stats, i: I, a: I, c: I, bs: &[I]) -> Vec<Triple> {
    bs.iter()
        .filter_map(|&b| {
            s.inc(5, 1);
            let mut base = [None; 4];
            base[C[i]] = Some(a);
            base[C[succ(i)]] = Some(b);
            base[C[i ^ 2]] = Some(c);
            let mut mask = Bits::new(g.w.xs.len());
            if g.partial(&base, &mut mask).is_some() {
                return None;
            }
            Some(Triple { ports: [a, b, c], mask })
        })
        .collect()
}

/// Vote triples from this side for its two bars (both sides nonempty)
fn send(
    g: &Grid,
    s: &mut Stats,
    i: I,
    side: &[Triple],
    other: &[Triple],
    v: &mut Votes,
    hearing: bool,
) {
    let n = g.w.xs.len();
    s.inc(10, side.len());
    for k in 0..2 {
        let j = (i + k) % 4;
        let mut supported = Vec::new();
        if hearing {
            let mut union = Bits::new(n);
            for t in other {
                union.or(&t.mask);
            }
            for &h in &g.w.arc[j] {
                let mut ok = Bits::new(g.s.lanes[&g.d.arcs()[h].id].ids.len());
                for x in union.iter() {
                    ok.add(g.w.via[h][x] as I);
                }
                supported.push((h, ok));
            }
        }
        for t in side {
            let entry = v.bar[j].entry([t.ports[k], t.ports[k + 1]]);
            if hearing {
                // OR: for any particular arc's hearing test this may
                // let in votes supported only by another orientation.
                let votes = entry.or_insert_with(|| Bits::new(n));
                for x in t.mask.iter() {
                    if supported.iter().any(|(h, m)| m.get(g.w.via[*h][x] as I)) {
                        votes.add(x);
                    }
                }
            } else {
                entry.or_default();
            }
        }
    }
}

pub(super) fn solve(g: &Grid, s: &mut Stats, cfg: Limits) -> Option<Votes> {
    let p = Paths::new(g);
    let i = p.split();
    let j = i ^ 2;
    let count = p.n[i] + p.n[j];
    if count > cfg.cap {
        return None;
    }
    s.inc(4, count);

    let mut v = Votes { full: true, bar: Default::default() };
    let other = side(&p, j);
    for ((a, c), bs) in side(&p, i) {
        let Some(ds) = other.get(&(c, a)) else {
            continue;
        };
        let left = eligible(g, s, i, a, c, &bs);
        if left.is_empty() {
            continue;
        }
        let right = eligible(g, s, j, c, a, ds);
        if right.is_empty() {
            continue;
        }
        send(g, s, i, &left, &right, &mut v, cfg.hearing);
        send(g, s, j, &right, &left, &mut v, cfg.hearing);
    }
    Some(v)
}
