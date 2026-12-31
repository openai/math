//! Gap and pair restrictions for AC. Pair blockers are seeded lazily
//! to avoid expansion by zone pairs not encountered.

use super::*;

/// (corner, site-local port, X zone, X pipe, Y zone)
type Scope = (u8, u32, u8, u8, u8);

pub struct Warm {
    seen: Bag<Scope>,
    pairs: Bag<u64>,
}

impl Warm {
    pub fn new(trace: &Trace) -> Self {
        Self { seen: Bag::new(), pairs: trace.pairs.iter().copied().collect() }
    }

    /// Preload compat conflicts
    pub fn gaps(s: &mut Solver, n: I) {
        for x in 0..n {
            let mut cube = BLANK;
            cube.a[X] = x as u8;
            for y in 0..n {
                cube.a[Z] = y as u8;
                s.leaf(
                    Clause {
                        cube,
                        pivot: D,
                        mask: !(arc_consistency::mark_gap(zone(x), zone(y)) as Mask),
                    },
                    Leaf::Gap,
                );
            }
        }
    }

    pub fn at(&mut self, s: &mut Solver, v: &View, b: &Base, i: I, z: u8) {
        let x = v.g.w.xs[i];
        let m = arc_consistency::gaps()[0][x.z as I][z as I];
        for u in 0..4 {
            let p = b[u].unwrap();
            let qx = v.qs[i][u];
            if !self.seen.insert((u as u8, small(p), x.z, qx, z)) {
                continue;
            }

            let mut cube = BLANK;
            cube.p[u] = v.ps[u][p];
            cube.a[X] = x.z;
            cube.a[X + 1 + u] = qx;
            cube.a[Z] = z;

            let p = v.g.d.dom[u][p];
            let t = v.g.s.vertices[&p.i].t;
            let via = |y| q(t, p.g.p(t, y));
            let k = p.i | via(x.p[u] as I) << 24;
            for (j, &y) in v.cat.pipes[z as I][u].iter().enumerate() {
                cube.a[Q + u] = j as u8;
                let h = k | via(y & 1023) << 40;
                for d in bits(m as u64) {
                    if self.pairs.contains(&((h | p.g.gap(d) << 36) as u64)) {
                        cube.a[D] = d as u8;
                        s.leaf(Clause::plain(cube), Leaf::Pair);
                    }
                }
            }
        }
    }
}
