//! Use the perpendicular axis on a bar (already pinned in the square)
//! to filter shots, if we know a root relation.

use super::*;

pub struct Pin {
    /// local ray index
    pub x: I,
    ok: Option<Vec<u16>>,
}

impl Dump for Pin {
    // Same representation as dump(x) in the off case
    fn dump(&self, w: &mut impl std::io::Write) {
        if let Some(rows) = &self.ok {
            I::MAX.dump(w);
            rows.dump(w);
        }
        assert_ne!(self.x, I::MAX);
        self.x.dump(w);
    }
    fn undump(r: &mut impl std::io::Read) -> Self {
        match I::undump(r) {
            I::MAX => Self { ok: Some(Dump::undump(r)), x: I::undump(r) },
            x => Self { ok: None, x },
        }
    }
}

impl Pin {
    pub fn new(on: bool, x: I, lane: &LaneX) -> Self {
        let ok = lane.rel.as_ref().filter(|_| on).map(|rel| {
            (0..lane.rays.len())
                .map(|y| {
                    let mut m = 0;
                    for k in 0..3 {
                        if rel.get(x, y, k) {
                            m |= 1 << lane.rays[x].diff(lane.rays[y], k);
                        }
                    }
                    m
                })
                .collect()
        });
        Self { x, ok }
    }

    pub fn enabled(&self) -> bool {
        self.ok.is_some()
    }
}

/// first pin obstruction, if any, with local ray indices
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct Bad {
    pub sp: I,
    pub x: I,
    pub d: I,
    pub y: I,
}
impl Bad {
    /// Blocked by zero-gap equality, no need to call prior
    pub fn collision(self) -> bool {
        self.d == 0 && self.x != self.y
    }

    /// Blocked by an endpoint static dyad constraint
    pub fn mismatch(self, s: &Snap) -> bool {
        let l = &s.lanes[&self.sp];
        let spine = &book().sp[self.sp];
        let x = l.rays[self.x];
        let y = l.rays[self.y];
        (0..2).any(|r| !source().pair[spine[r].t][x.q[r]][self.d].get(y.q[r]))
    }

    pub fn cheap(self, s: &Snap) -> bool {
        self.collision() || self.mismatch(s)
    }
}

pub fn bad(s: &Snap, d: &Data, w: &Shots, i: I) -> Option<Bad> {
    let mut first = None;
    for (h, (r, a)) in d.rows.iter().zip(d.arcs()).enumerate() {
        let Some(ok) = &r.pin.ok else {
            continue;
        };
        let pin = w.sq.axis(a.u[0], 1 - r.i % 2);
        let gap = a.g[0].gap(pin.gap(zone(w.xs[i].z as I)));
        let y = w.via[h][i] as I;
        if ok[y] >> gap & 1 == 0 {
            let x = r.pin.x;
            let rays = &s.lanes[&a.id].rays;
            assert!((0..3).any(|k| rays[x].diff(rays[y], k) == gap && rays[x].permits(rays[y], k)));
            let b = Bad { sp: a.id, x, d: gap, y };
            if b.cheap(s) {
                return Some(b);
            }
            first.get_or_insert(b);
        }
    }
    first
}
