//! Count orientation witnesses per pipe to cover every bar. Share frame-change witnesses
//! through the fare table.

use super::*;

type Orient = (I, G);

fn orients(p: I) -> Vec<Orient> {
    let (t, i) = (p >> 10, p % 1024);
    let mut ways = vec![];
    if i < ty(t).p.len() {
        let q = pipe(t, i);
        if q.on() {
            for r in [0, 1] {
                let a = book().sp[q.id][r];
                if a.t != t {
                    continue;
                }
                for &g in &ty(t).sym {
                    if g.p(t, i) == a.p {
                        ways.push((r, g));
                    }
                }
            }
        }
    }
    assert!(ways.len() <= 8);
    ways
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Fare {
    pipe: I,
    spine: I,
    ord: I,
    near_g: G,
    far_g: G,
    near_o: Orient,
    far_o: Orient,
}

impl Fare {
    const WIDTH: I = 12 + 7 + 3 + 2 * 11 + 2 * 12;

    fn write(self, w: &mut Writer) {
        w.put(12, self.pipe);
        w.put(7, self.spine);
        w.put(3, self.ord);
        w.put(11, self.near_g.0);
        w.put(11, self.far_g.0);
        w.orient(self.near_o.0, self.near_o.1);
        w.orient(self.far_o.0, self.far_o.1);
    }
}

pub(super) fn write(pack: &Pack, src: &Source) {
    let ways = vec_n(4096, orients);
    pack.table("count", 4, &ways, |w, v| w.put(4, v.len()));
    pack.lut("offer", 12, 4096 * 8, |w, i| {
        let (r, g) = ways[i / 8].get(i % 8).copied().unwrap_or((0, ID));
        w.orient(r, g);
    });
    pack.lut("ord", 6, 4096 * 128, |w, i| {
        let p = i / 128;
        let g = ty(p >> 10).sym.get(i % 128).copied().unwrap_or(ID);
        for r in [0, 1] {
            w.put(3, ways[p].iter().position(|&o| o == (r, g)).unwrap_or(0));
        }
    });

    let mut prefix = vec![0];
    let mut memo = BTreeMap::new();
    let mut fares = vec![];
    let mut refs = vec![];

    for &id in &src.sel {
        let sq = &book().sq[id];
        sq.each(|i, c, _| {
            for j in [0, 1] {
                if !pipe(c.t, c.p[j]).on() {
                    continue;
                }
                let p = (c.t << 10) + c.p[j];
                sq.bar(i, j, |spine, r, g, _| {
                    let near_o = (r, g[r]);
                    let fare = Fare {
                        pipe: p,
                        spine,
                        ord: ways[p].iter().position(|&o| o == near_o).unwrap(),
                        near_g: c.g,
                        far_g: sq.corner(i ^ (1 << j)).g,
                        near_o,
                        far_o: (1 - r, g[1 - r]),
                    };
                    let k = intern(&mut memo, fare);
                    if k == fares.len() {
                        fares.push(fare);
                    }
                    refs.push(k);
                });
            }
        });
        prefix.push(refs.len());
    }

    pack.table("prefix", 20, &prefix, |w, &x| w.put(20, x));
    pack.table("fare", Fare::WIDTH, &fares, |w, &x| x.write(w));
    pack.table("ref", 15, &refs, |w, &x| w.put(15, x));
}
