//! Positive constraints.

use super::*;

impl Catalog {
    pub fn new(g: &Grid, sites: &[Site]) -> Self {
        let sq = g.w.sq;
        let ports = from_fn(|u| {
            let mut ps: Vec<_> =
                sites.iter().flat_map(|s| s.job.data.dom[u].iter().map(|&p| port(p))).collect();
            unique(&mut ps);
            assert!(ps.len() <= ANY_P as I);
            ps
        });
        let zones = vec_n(sq.layers() * 6, |i| zone_code(sq, zone(i)));
        assert!(zones.len() <= ANY as I);

        // Raw shots decrease. Use the first site's pipe alphabets.
        let mut pipes = vec_n(zones.len(), |_| from_fn(|_| vec![]));
        for x in &g.w.xs {
            for u in 0..4 {
                pipes[x.z as I][u].push(q(sq.corner(u).t, x.p[u] as I));
            }
        }
        for v in pipes.iter_mut().flatten() {
            unique(v);
            v.shrink_to_fit();
            assert!(v.len() <= ANY as I, "square {} alphabet {}", g.d.sq, v.len());
        }
        Self { square: g.d.sq, ports, zones, pipes, tickets: vec![] }
    }
}

/// Codes at current site.
pub struct View<'a> {
    pub cat: &'a Catalog,
    pub g: &'a Grid<'a>,
    /// corner port codes
    pub ps: [Vec<u16>; 4],
    /// raw shots pipe codes
    pub qs: Vec<[u8; 4]>,
}

impl<'a> View<'a> {
    pub fn new(cat: &'a Catalog, g: &'a Grid<'a>) -> Self {
        let ps = from_fn(|u| {
            g.d.dom[u]
                .iter()
                .map(|&p| cat.ports[u].binary_search(&port(p)).unwrap() as u16)
                .collect()
        });
        let qs =
            g.w.xs
                .iter()
                .map(|x| {
                    from_fn(|u| {
                        let a = q(g.w.sq.corner(u).t, x.p[u] as I);
                        cat.pipes[x.z as I][u].binary_search(&a).unwrap() as u8
                    })
                })
                .collect();
        Self { cat, g, ps, qs }
    }

    pub fn base(&self, b: &Base) -> Cube {
        Cube { p: from_fn(|u| b[u].map_or(ANY_P, |x| self.ps[u][x])), ..BLANK }
    }

    pub fn stage(&self, site: I) -> Stage {
        let mut r = Stage {
            site,
            zone: 0,
            one: vec![[0; 4]; self.cat.zones.len()],
            two: self
                .cat
                .pipes
                .iter()
                .map(|ps| from_fn(|u| from_fn(|j| vec![0; ps[u ^ (j + 1)].len()])))
                .collect(),
        };
        for (x, a) in self.g.w.xs.iter().zip(&self.qs) {
            let z = x.z as I;
            r.zone |= 1 << z;
            for u in 0..4 {
                r.one[z][u] |= 1 << a[u];
                for j in 0..2 {
                    r.two[z][u][j][a[u ^ (j + 1)] as I] |= 1 << a[u];
                }
            }
        }
        r
    }
}

impl Stage {
    pub fn restrict(&self, s: &mut Solver) {
        let mut domain =
            |cube, pivot, m: Mask| s.leaf(Clause { cube, pivot, mask: !m }, Leaf::Domain);
        domain(BLANK, Z, self.zone);
        for (z, ms) in self.one.iter().enumerate() {
            if self.zone >> z & 1 == 0 {
                continue;
            }
            let mut k = BLANK;
            k.a[Z] = z as u8;
            for u in 0..4 {
                let p = Q + u;
                domain(k, p, ms[u]);
                for j in 0..2 {
                    for (v, &m) in self.two[z][u][j].iter().enumerate() {
                        if m == 0 || m == ms[u] {
                            continue;
                        }
                        let mut r = k;
                        r.a[Q + (u ^ (j + 1))] = v as u8;
                        domain(r, p, m);
                    }
                }
            }
        }
    }
}
