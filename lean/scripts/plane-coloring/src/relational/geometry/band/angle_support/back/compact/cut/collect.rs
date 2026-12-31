//! Convert compact logs to cut dictionary.

use super::*;

#[derive(Default)]
struct Sets<A>(HashMap<Vec<A>, usize>);

impl<A: std::hash::Hash + Eq> Sets<A> {
    fn id(&mut self, x: Vec<A>) -> usize {
        let n = self.0.len();
        *self.0.entry(x).or_insert(n)
    }
    fn finish(self) -> (usize, Vec<Vec<A>>) {
        let n = self.0.len();
        let mut out: Vec<_> = (0..n).map(|_| vec![]).collect();
        for (x, j) in self.0 {
            out[j] = x;
        }
        (bits(n), out)
    }
}

fn ns(w: usize, x: Vec<usize>) -> Table {
    Table::lit(Column::from_fn(w, x.len(), |i| Bv::new(w, x[i])))
}

// From port-frame state in solver log to raw Coord pair.
//
// On the cells/states of interest the coordinate transformations
// are meant to be inverses on legal tones, and to respect arcs.
// Like everything here, this needn't be trusted: if this property
// failed, our proof request might not succeed. SpineReach only uses
// the new coordinates and doesn't require relating the two graphs.
fn coord(key: Tm) -> Tm {
    // Bit 15 in new logs means entire cell (all tone pairs).
    cells(key).app(key.extract(PREF + 15, 1)).app(tones(key))
}

fn prepare(log: Log, rw: usize) -> (Column, Column) {
    drop(log.payload);
    let n = log.key.len();
    let k = Tm::var(log.key.w(), 0);
    let coord = crate::relational_algebra::Program::new(&[k], &[coord(k)])
        .eval(n, &[&log.key])
        .pop()
        .unwrap();

    let cuts = Column::from_fn(PREF + rw, n, |j| {
        log.key.get(j).resize(PREF).app(&Bv::new(rw, log.rank[j] as usize))
    });
    (cuts, coord)
}

pub(super) fn go(log: Log, p: &Pack) -> Cuts {
    let rw = p.rank_w();
    let mut masks = Sets::default();
    let mut shapes = Sets::default();
    let mut cuts = Column::new(PREF + rw);
    let mut shape = vec![];

    {
        let mut full = None;
        let (keys, coord) = prepare(log, rw);
        for block in keys.argsort().chunk_by(|&a, &b| keys.cmp_at(a, b).is_eq()) {
            cuts.push(&keys.get(block[0]));
            let mut slots = BTreeMap::new();
            for &j in block {
                let x = coord.word(j, 0) as usize;
                slots.entry(x >> 9).or_insert_with(Vec::new).push(x & 511);
            }
            let slots = slots
                .into_iter()
                .map(|(c, mut xs)| {
                    if xs.iter().any(|&x| x >= 256) {
                        let m = full.get_or_insert_with(|| masks.id((0..256).collect()));
                        return (c, *m);
                    }
                    xs.sort_unstable();
                    xs.dedup();
                    (c, masks.id(xs))
                })
                .collect();
            shape.push(shapes.id(slots));
        }
    }
    let (sw, shapes) = shapes.finish();
    let (mw, masks) = masks.finish();
    let mut slots = Column::new(sw + 9);
    let mut mask = vec![];
    let mut members = Column::new(mw + 8);
    eprintln!("{NAME} {} cuts, {} shapes, {} masks", cuts.len(), shapes.len(), masks.len());
    for (j, xs) in shapes.into_iter().enumerate() {
        let key = Bv::new(sw, j);
        for (c, m) in xs {
            slots.push(&key.app(&Bv::new(9, c)));
            mask.push(m);
        }
    }
    for (j, xs) in masks.into_iter().enumerate() {
        let key = Bv::new(mw, j);
        for x in xs {
            members.push(&key.app(&Bv::new(8, x)));
        }
    }

    Cuts {
        rw,
        cuts: Table::lit(cuts),
        shape: ns(sw, shape),
        slots: Table::lit(slots),
        mask: ns(mw, mask),
        members: Table::lit(members),
    }
}
