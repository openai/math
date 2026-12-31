//! A pair of rays on a lane must fit *both* in one row at
//! each endpoint.

use super::*;

impl Solver {
    pub(super) fn both(&mut self, args: &[&str]) {
        let selector = args.first().copied().unwrap_or("");
        let sides = args.get(1).copied().unwrap_or("lr");
        assert!(args.len() <= 2);
        for b in sides.bytes() {
            let side = match b {
                b'l' => 0,
                b'r' => 1,
                _ => panic!("bad side"),
            };
            let stamp = self.clock.tick();
            let epoch = self.net.nodes.epoch;
            // Uses high tag to distinguish root BothVote losses.
            let tag = small(2 * epoch + side) | (1 << 31);
            let old = par(
                &mut self.net.ls,
                || (),
                |_, _, l| {
                    let run = selected(l, selector);
                    let rel = l.rel.as_mut().unwrap();
                    let old = rel.clone();
                    if run {
                        vote(rel, &l.half[side]);
                    }
                    Some(old)
                },
            );
            self.log.root.remember(stamp, Some(tag), &self.net.ls, old);
        }
    }
}

fn vote(rel: &mut Relation, h: &[(Port, Bits)]) {
    let mut tr = vec![Bits::new(h.len()); rel.n];
    for (i, (_, row)) in h.iter().enumerate() {
        for x in row.iter() {
            tr[x].add(i);
        }
    }
    for (j, batch) in rel.batch.iter_mut().enumerate() {
        for (x, r) in batch.iter_mut().enumerate().skip(j * B) {
            for t in (r[0] | r[1] | r[2]).iter() {
                let y = j * B + t;
                if y > x {
                    break;
                }
                if !tr[x].any_and(&tr[y]) {
                    for s in &mut *r {
                        s.del(t);
                    }
                }
            }
        }
    }
    rel.meet();
}
