//! Seed static bar blockers. Any demanded earlier lane loss may
//! be applied through matching projections. Also cheap pin conflicts.

use super::*;
use std::collections::BTreeSet;

type Tile = (u8, [u8; 2]);

pub fn seed(s: &mut Solver, v: &View, trace: &Trace) {
    let g = v.g;
    let mut one: [BTreeSet<I>; 4] = Default::default();
    let mut two: [BTreeSet<[I; 2]>; 4] = Default::default();
    for b in trace.bases.keys() {
        for i in 0..4 {
            if let Some(p) = b[i] {
                one[i].insert(p);
            }
            if let [Some(p), Some(q)] = ends(i).map(|u| b[u]) {
                two[i].insert([p, q]);
            }
        }
    }

    for i in 0..4 {
        for (k, &h) in g.w.arc[i].iter().enumerate() {
            let a = g.d.arcs()[h];
            let lane = &g.s.lanes[&a.id];
            let r = &g.d.rows[h];
            let mut via = vec![vec![]; lane.ids.len()];
            for (j, x) in g.w.xs.iter().enumerate() {
                via[g.w.via[h][j] as I].push((x.z, a.u.map(|u| v.qs[j][u])));
            }
            for ts in &mut via {
                unique(ts);
            }

            let mut add = |mut cube: Cube, (z, q): Tile, y: I, gate: bool| {
                cube.a[Z] = z;
                cube.a[Q + a.u[0]] = q[0];
                cube.a[Q + a.u[1]] = q[1];
                s.leaf(
                    Clause::plain(cube),
                    Leaf::Bridge {
                        bar: small(a.bar[0]),
                        y: small(lane.ids[y]),
                        ends: a.u.map(|u| u as u8),
                        gate,
                    },
                );
            };

            if r.pin.enabled() {
                let axis = g.w.sq.axis(a.u[0], 1 - i % 2);
                for (y, ts) in via.iter().enumerate() {
                    for &t in ts {
                        let d = a.g[0].gap(axis.gap(zone(t.0 as I)));
                        let b = pins::Bad { sp: a.id, x: r.pin.x, d, y };
                        if b.cheap(g.s) || trace.pin.binary_search(&b).is_ok() {
                            add(BLANK, t, y, false);
                        }
                    }
                }
            }

            let mut edges = |cube, kind, row| {
                if let Some(ys) = trace.edges.get(&(a.id, kind, row)) {
                    for y in ys.iter() {
                        for &t in &via[y] {
                            add(cube, t, y, kind == 2 && lane.gated);
                        }
                    }
                }
            };

            for j in 0..2 {
                let u = a.u[j];
                for &p in &one[u] {
                    let mut cube = BLANK;
                    cube.p[u] = v.ps[u][p];
                    edges(cube, j, r.h[j][p] as I);
                }
            }
            let [u, w] = ends(i);
            for p in &two[i] {
                let mut cube = BLANK;
                cube.p[u] = v.ps[u][p[0]];
                cube.p[w] = v.ps[w][p[1]];
                edges(cube, 2, g.bar[i][p].rows[k]);
            }
        }
    }
}
