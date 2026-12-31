//! Selective retention of expensive sweep outputs.
//!
//! Goal is not immediate saturation of lane losses; it's finding
//! enough "seeds" for cheaper propagation (and, after propagation,
//! perhaps cheaper proofs in the next expensive sweep).
//!
//! Main heuristic for half-links: prefer groups causing an immediate
//! node projection loss. For example, killing all y in this job with
//! a particular gap and query pipe may force a dyad loss via play,
//! perhaps after relaying votes through symmetries of the pivot bar.
//! Seek cheap groups. A second target is losing a ray globally.
//!
//! Optional spec after layers in t command. Applies to H only. Try
//! d4r2 : dyad cost≤4, global ray cost≤2. Always try row deaths;
//! each heuristic gets 0 cap unless specified.

use super::*;
use rows::Work;

#[derive(Copy, Clone)]
struct SideInfo<'a> {
    v: &'a VVert,
    g: G,
    p: I, // pivot
    r: I,
}

fn info<'a>(w: &Work, vs: &'a [VVert]) -> SideInfo<'a> {
    let r = w.half.unwrap();
    let h = w.k.p[r];
    SideInfo { v: &vs[h.i], g: h.g, p: h.pivot(book().sp[w.k.sp][r]), r }
}

impl SideInfo<'_> {
    fn sym(self, p: I) -> (I, I) {
        (self.v.ctx, self.v.sym.iter().map(|g| g.p(self.v.t, p)).min().unwrap())
    }

    fn query(self, y: Ray) -> (I, I) {
        (self.g.p(self.v.t, y.q[self.r]), self.g.gap(y.gap(self.r)))
    }

    fn dyad(self, q: I, d: I) -> (I, I, I, I) {
        self.v
            .sym
            .iter()
            .map(|g| {
                let a = g.p(self.v.t, self.p);
                let b = g.p(self.v.t, q);
                let e = g.gap(d);
                (self.v.ctx, a, b, e).min((self.v.ctx, b, a, neg(e)))
            })
            .min()
            .unwrap()
    }
}

fn offer<K: Ord, V: Ord>(map: &mut BTreeMap<K, V>, key: K, val: V) {
    use std::collections::btree_map::Entry;
    match map.entry(key) {
        Entry::Vacant(e) => {
            e.insert(val);
        }
        Entry::Occupied(mut e) => {
            if val < *e.get() {
                e.insert(val);
            }
        }
    }
}

fn limit(s: &str, c: char) -> I {
    let Some((_, tail)) = s.split_once(c) else {
        return 0;
    };
    let ds = tail.len() - tail.trim_start_matches(|c: char| c.is_ascii_digit()).len();
    if ds == 0 { I::MAX } else { tail[..ds].parse().unwrap() }
}

/// Keep a smallest half job per pivot orbit on its node.
/// Other orientations here would often give similar losses
/// via symmetry and square votes, though we do not assume this.
pub(super) fn coalesce(js: &mut Vec<Work>, vs: &[VVert]) {
    let mut keep = vec![true; js.len()];
    let mut groups = BTreeMap::new();
    for (i, w) in js.iter().enumerate() {
        if w.half.is_some() {
            keep[i] = false;
            let s = info(w, vs);
            offer(&mut groups, s.sym(s.p), (w.row.count(), i));
        }
    }
    for (_, i) in groups.into_values() {
        keep[i] = true;
    }
    let mut bits = keep.into_iter();
    js.retain(|_| bits.next().unwrap());
}

/// Pre: job row updated to angular survivors.
/// May restore any losses, keeping the records in sync.
pub(super) fn restrict(js: &mut [Work], rs: &mut [Option<Record>], vs: &[VVert], spec: &str) {
    // 'j': in joined jobs retain only full-row deaths.
    if spec.contains('j') {
        for (w, r) in js.iter_mut().zip(rs.iter_mut()) {
            if w.half.is_none() && r.as_ref().is_some_and(|rec| rec.losses.is_some()) {
                *w.row = r.take().unwrap().input;
            }
        }
    }
    let dl = limit(spec, 'd');
    let rl = limit(spec, 'r');

    // Only half jobs that have proposed losses.
    let jobs: Vec<_> = (0..js.len()).filter(|&i| js[i].half.is_some() && rs[i].is_some()).collect();

    // Full deaths sought modulo symmetry. Prefer smaller jobs.
    let mut tried = 0;
    let mut dead = BTreeMap::new();
    for &i in &jobs {
        let rec = rs[i].as_ref().unwrap();
        tried += rec.losses.as_ref().map_or(1, Vec::len);
        if rec.losses.is_none() {
            let s = info(&js[i], vs);
            offer(&mut dead, s.sym(s.p), (rec.input.count(), i));
        }
    }
    let mut full = vec![false; js.len()];
    for &(_, i) in dead.values() {
        full[i] = true;
    }

    // Offer dyads with complete depletion.
    let mut dyads = BTreeMap::new();
    if dl > 0 {
        const LIVE: I = 1 << 20;
        for &i in &jobs {
            let w = &js[i];
            let s = info(w, vs);
            if dead.contains_key(&s.sym(s.p)) {
                continue;
            }

            let rec = rs[i].as_ref().unwrap();
            let mut cost = vec![[0; 12]; ty(s.v.t).p.len()];
            let mut n = 0;
            for x in rec.input.iter() {
                n += 1;
                let (q, d) = s.query(w.rays[x]);
                if w.row.get(x) {
                    cost[q][d] = LIVE;
                } else {
                    cost[q][d] += 1;
                }
            }
            for (q, row) in cost.into_iter().enumerate() {
                for (d, c) in row.into_iter().enumerate() {
                    if c > 0 && c < LIVE && c <= dl && !dead.contains_key(&s.sym(q)) {
                        offer(&mut dyads, s.dyad(q, d), (c, n, i, q, d));
                    }
                }
            }
        }
    }

    let mut take: Vec<Bits> = rs
        .iter()
        .zip(js.iter())
        .map(|(r, w)| Bits::new(if r.is_some() { w.ids.len() } else { 0 }))
        .collect();

    // Extra loss candidates targeting global ray bans.
    let maxray = js.iter().filter_map(|w| w.ids.last().copied()).max().unwrap_or(0);
    let mut extra = vec![[vec![], vec![]]; maxray + 1];

    for &i in &jobs {
        let w = &js[i];
        let s = info(w, vs);
        if dead.contains_key(&s.sym(s.p)) {
            continue;
        }
        let rec = rs[i].as_ref().unwrap();
        for x in rec.input.iter().filter(|&x| !w.row.get(x)) {
            let (q, d) = s.query(w.rays[x]);
            if let Some(&(_, _, j, u, a)) = dyads.get(&s.dyad(q, d)) {
                if (j, u, a) == (i, q, d) {
                    take[i].add(x);
                }
            } else if rl > 0 && !dead.contains_key(&s.sym(q)) {
                extra[w.ids[x]][s.r].push((i, x));
            }
        }
    }

    if rl > 0 {
        let mut live = vec![[false; 2]; maxray + 1];
        for w in js.iter() {
            if let Some(r) = w.half {
                for x in w.row.iter() {
                    live[w.ids[x]][r] = true;
                }
            }
        }
        for (survived, both) in live.iter().zip(&extra) {
            // Optional "!": when sampling one orientation only,
            // avoid preferring an empty side.
            let useful = |r: I| !survived[r] && (!spec.contains('!') || !both[r].is_empty());
            if let Some(r) = (0..2).filter(|&r| useful(r)).min_by_key(|&r| both[r].len()) {
                if both[r].len() <= rl {
                    for &(i, x) in &both[r] {
                        take[i].add(x);
                    }
                }
            }
        }
    }

    // Undo all but retained losses.
    let mut paid = dead.len();
    let mut selected = dead.len();
    for &i in &jobs {
        if full[i] {
            continue;
        }
        let w = &mut js[i];
        let mut rec = rs[i].take().unwrap();
        if take[i].any() {
            selected += 1;
            paid += take[i].count();
            *w.row = rec.input.clone();
            rec.losses = Some(
                take[i]
                    .iter()
                    .map(|x| {
                        w.row.del(x);
                        small(w.ids[x])
                    })
                    .collect(),
            );
            rs[i] = Some(rec);
        } else {
            *w.row = rec.input;
        }
    }
    println!(
        "seed jobs {selected}/{} losses {paid}/{tried} has {} dyads {}",
        jobs.len(),
        dead.len(),
        dyads.len()
    );
}
