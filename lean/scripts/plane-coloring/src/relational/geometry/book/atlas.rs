//! Columns of the base corner atlas.

use super::*;

struct Bar {
    sq: I,
    i: I,
    j: I,
    r: I,
    g: [G; 2],
    y: I,
}

pub fn write(s: &Source, p: &Pack) {
    p.table("square", 148, &s.sel, |w, &id| w.square(&book().sq[id]));

    let rays: Vec<_> = s
        .rays()
        .into_iter()
        .enumerate()
        .flat_map(|(sp, rays)| rays.into_iter().map(move |y| (sp, y)))
        .collect();
    p.table("ray", 35, &rays, |w, &(sp, y)| {
        w.put(7, sp);
        w.put(4, y.d);
        for r in [0, 1] {
            w.q(book().sp[sp][r].t, y.q[r]);
        }
    });

    let mut bars = vec![];
    for (sq, &id) in s.sel.iter().enumerate() {
        let sqr = &book().sq[id];
        sqr.each(|i, c, _| {
            for j in [0, 1] {
                if !pipe(c.t, c.p[j]).on() {
                    continue;
                }
                sqr.bar(i, j, |sp, r, g, ray| {
                    let y = rays.binary_search(&(sp, ray)).unwrap();
                    bars.push(Bar { sq, i, j, r, g, y });
                });
            }
        });
    }
    p.table("bar", 63, &bars, |w, b| {
        w.put(18, b.sq);
        w.put(2, b.i);
        w.put(1, b.j);
        w.orient(b.r, b.g[b.r]);
        w.orient(1 - b.r, b.g[1 - b.r]);
        w.put(18, b.y);
    });

    // Chunked lookup p,q -> 12-bit set of gaps. Low nibble in second table.
    let mut dense = vec![0; 1 << 22];
    for t in 0..4 {
        for (i, line) in s.pair[t].iter().enumerate() {
            for (d, qs) in line.iter().enumerate() {
                for j in qs.iter() {
                    dense[(t << 20) + (i << 10) + j] |= 1 << d;
                }
            }
        }
    }
    let mut ids = BTreeMap::new();
    p.lut("chunk", 16, 1 << 18, |w, i| {
        w.put(16, intern(&mut ids, &dense[i * 16..i * 16 + 16]));
    });
    let mut cells = vec![0; ids.len() * 16];
    for (values, i) in ids {
        cells[i * 16..i * 16 + 16].copy_from_slice(values);
    }
    p.table("cell", 12, &cells, |w, &gaps| w.put(12, gaps));
}
