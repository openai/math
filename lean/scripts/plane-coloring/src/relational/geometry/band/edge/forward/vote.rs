//! Joining and voting.

use super::*;

impl Solver {
    pub(super) fn tidy(&mut self) {
        let s = self.clock.reserve(4);
        let epoch = self.net.nodes.epoch;
        let mut items: Vec<Both> = self.net.ls.iter_mut().zip(&mut self.log.tape).collect();
        par(
            &mut items,
            || (),
            |_, _, (l, t)| {
                vote_h(l, t, s, epoch);
                vote_r(l, t, s + 2, epoch);
                empty(l, t, s + 3);
            },
        );
    }

    /// `j:lanes[:pay[:limit]]`
    pub(super) fn join(&mut self, args: &[&str]) {
        let mode = args.get(1).copied().unwrap_or("");
        let limit = args.get(2).map_or(100_000, |x| x.parse().unwrap());

        let mut goal: Vec<Bits> = self.net.ls.iter().map(|l| Bits::new(l.rays.len())).collect();
        if mode == "pay" {
            for &i in &self.net.sq {
                let sq = &book().sq[source().sel[i]];
                if sq.c.iter().flatten().any(|&c| payspair(c)) {
                    sq.bars(|u, j| {
                        sq.bar(u, j, |id, _, _, y| {
                            if let Ok(x) = self.net.ls[id].rays.binary_search(&y) {
                                goal[id].add(x);
                            }
                        })
                    });
                }
            }
        } else {
            assert!(mode.is_empty());
        }

        let s = self.clock.tick();
        let vs = &self.net.nodes.vs;
        for ((l, t), g) in self.net.ls.iter_mut().zip(&mut self.log.tape).zip(goal) {
            if l.join.is_some() || !selected(l, args[0]) || (!mode.is_empty() && !g.any()) {
                continue;
            }
            let want = (!mode.is_empty()).then_some(g);
            if let Some(j) = join(l, t, s, vs, want, limit) {
                if let Some(w) = &j.want {
                    for x in w.iter() {
                        self.log.wants[l.ids[x]] = 1;
                    }
                }
                l.join = Some(j);
            } else {
                println!("lane {} not joined", l.id);
            }
        }
        self.tidy();
    }
}

/// Generate joined rows, filtered for compulsory overlaps of the sets
/// of rays on both sides (gap, marker, and gate constraints).
fn join(
    l: &LaneX,
    t: &mut Tape,
    s: Stamp,
    vs: &[VVert],
    want: Option<Bits>,
    limit: I,
) -> Option<Joined> {
    let start = t.drop.len();
    let active: [_; 2] = from_fn(|r| {
        let mut opts = vec![];
        for &(p, ref row) in &l.half[r] {
            if want.as_ref().is_some_and(|w| !row.any_and(w)) {
                let k = L { want: true, ..L::half(l.id, r, p) };
                t.drop.push((k.pack(), small(s), WANT));
                continue;
            }

            let v = &vs[p.i];
            let sep = if r == 0 { 12 } else { 0 };
            let mut queries: Vec<(Bits, Need)> = (0..sep)
                .map(small)
                .chain(v.marks.iter().map(|&m| mark(r, m)))
                .map(|d| (Bits::new(l.rays.len()), d))
                .collect();
            for x in row.iter() {
                let y = l.rays[x];
                if sep == 12 {
                    queries[y.d].0.add(x);
                }
                for i in bits(v.dot[p.g.p(v.t, y.q[r])] as u64) {
                    queries[sep + i].0.add(x);
                }
            }
            if r == 0 {
                if let Some(w) = &want {
                    let mut hit = row.clone();
                    hit.cut(w);
                    queries.push((hit, WANT));
                }
            }
            queries.sort_by_key(|q| q.0.count());
            opts.push((p, row, queries));
        }
        opts
    });

    let mut rows = vec![];
    for &(x, left, ref asks) in &active[0] {
        for &(y, right, ref also) in &active[1] {
            if let Some(q) = asks
                .iter()
                .find(|q| !q.0.any_and(right))
                .or_else(|| also.iter().find(|q| !q.0.any_and(left)))
            {
                let k = L { sp: l.id, p: [x, y], want: want.is_some() };
                t.drop.push((k.pack(), small(s), q.1));
            } else {
                if rows.len() >= limit {
                    t.drop.truncate(start);
                    return None;
                }
                let mut row = left.clone();
                row.cut(right);
                rows.push(([x, y], row));
            }
        }
    }
    Some(Joined { want, rows })
}

/// Votes from joined rows to halves. A ray in a half (wanted, if there's a
/// gate) must be possible on some joint row.
fn vote_h(l: &mut LaneX, t: &mut Tape, s: Stamp, epoch: I) {
    let Some(j) = &mut l.join else {
        return;
    };
    let ix: [HashMap<_, _>; 2] =
        from_fn(|r| l.half[r].iter().enumerate().map(|(i, (p, _))| (*p, i)).collect());
    let mut votes: [_; 2] = from_fn(|r| vec![Bits::new(l.rays.len()); ix[r].len()]);

    j.rows.retain_mut(|(p, row)| {
        let (Some(&u), Some(&v)) = (ix[0].get(&p[0]), ix[1].get(&p[1])) else {
            return false;
        };
        row.cut(&l.half[0][u].1);
        row.cut(&l.half[1][v].1);
        if !row.any() || j.want.as_ref().is_some_and(|w| !row.any_and(w)) {
            let k = L { sp: l.id, p: *p, want: j.want.is_some() };
            t.drop.push((k.pack(), small(s), if row.any() { WANT } else { 0 }));
            return false;
        }
        votes[0][u].or(row);
        votes[1][v].or(row);
        true
    });

    for (r, (h, v)) in l.half.iter_mut().zip(votes).enumerate() {
        for ((p, row), bits_yes) in h.iter_mut().zip(v) {
            let mut no = vec![];
            for (i, (word, y)) in row.0.iter_mut().zip(bits_yes.0).enumerate() {
                let mut loss = *word & !y;
                if let Some(w) = &j.want {
                    loss &= w.0[i];
                }
                *word ^= loss;
                for b in bits(loss) {
                    no.push(small(l.ids[64 * i + b]));
                }
            }
            if !no.is_empty() {
                t.front.push((
                    L::half(l.id, r, *p).pack(),
                    small(s + 1),
                    small(epoch),
                    (1 - r) as u8,
                    j.want.is_some(),
                    no,
                ));
            }
        }
    }
}

/// Votes from halves to unconstrained link.
fn vote_r(l: &mut LaneX, t: &mut Tape, s: Stamp, epoch: I) {
    let mut keep = Bits::new(l.rays.len());
    for x in 0..l.rays.len() {
        keep.add(x);
    }
    for r in 0..2 {
        let mut yes = Bits::new(l.rays.len());
        for (_, row) in &l.half[r] {
            yes.or(row);
        }
        let mut no = vec![];
        for x in keep.iter() {
            if !yes.get(x) {
                no.push(small(l.ids[x]));
            }
        }
        if !no.is_empty() {
            t.front.push((L::root(l.id).pack(), small(s), small(epoch), r as u8, false, no));
            keep.cut(&yes);
        }
    }

    if keep.count() == l.rays.len() {
        return;
    }
    let old: Vec<_> = keep.iter().collect();
    let mut map = vec![0; l.rays.len()];
    for (i, &x) in old.iter().enumerate() {
        map[x] = i;
    }

    let narrow = |row: &mut Bits| {
        row.cut(&keep);
        let mut tmp = Bits::new(old.len());
        for x in row.iter() {
            tmp.add(map[x]);
        }
        *row = tmp;
    };
    for (_, row) in l.half.iter_mut().flatten() {
        narrow(row);
    }
    if let Some(j) = &mut l.join {
        if let Some(w) = &mut j.want {
            narrow(w);
        }
        for (_, row) in &mut j.rows {
            narrow(row);
        }
    }
    if let Some(rel) = &mut l.rel {
        *rel = rel.restrict(&old);
    }
    l.rays = select(&l.rays, &old);
    l.ids = select(&l.ids, &old);
}

/// Clear empty rows; already enough to ask for the zero-gap reading.
fn empty(l: &mut LaneX, t: &mut Tape, s: Stamp) {
    for r in 0..2 {
        l.half[r].retain(|(p, row)| {
            if row.any() {
                return true;
            }
            t.drop.push((L::half(l.id, r, *p).pack(), small(s), 0));
            false
        });
    }
    if let Some(j) = &mut l.join {
        j.rows.retain(|(p, row)| {
            if row.any() {
                return true;
            }
            let k = L { sp: l.id, p: *p, want: j.want.is_some() };
            t.drop.push((k.pack(), small(s), 0));
            false
        });
    }
}
