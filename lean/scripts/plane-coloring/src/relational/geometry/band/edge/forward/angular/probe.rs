use super::*;

fn initial(i: &Input, r: &Relation, cols: &[usize]) -> Vec<[u64; 3]> {
    let mut rows = vec![[0; 3]; i.ix.len()];
    // Gather columns from root relation.
    for (j, &c) in cols.iter().enumerate() {
        let y = i.ix[c];
        for (row, &x) in rows.iter_mut().zip(&i.ix) {
            for k in 0..3 {
                row[k] |= (r.get(x, y, k) as u64) << j;
            }
        }
    }
    let query: Vec<_> = (0..i.ix.len()).collect();
    let masks = i.masks(&query, cols);
    for (x, row) in rows.iter_mut().enumerate() {
        let allow = masks.ask(x, i.ray[x].slot());
        for k in 0..3 {
            row[k] &= allow[2 - k].0[0];
        }
    }
    rows
}

// Start from raw compatibility for adjacent pairs.
fn arcs(i: &Input, r: &Relation, emit: &mut dyn FnMut(usize, usize)) {
    let mut right = vec![[Set::ZERO; 6]; r.batch.len()];
    let mut index = vec![usize::MAX; r.n];
    for (y, &v) in i.ix.iter().enumerate() {
        right[v / B][(i.ray[y].slot() + 5) % 6].add(v % B);
        index[v] = y;
    }
    for (b, packet) in r.batch.iter().enumerate() {
        for (x, &u) in i.ix.iter().enumerate() {
            let cols = packet[u][EQ] & right[b][i.ray[x].slot()];
            for j in cols.iter() {
                let y = index[B * b + j];
                let ok = (0..2).all(|s| i.data[s].a.get(i.p[s][x], i.k.p[s].g.gap(2), i.p[s][y]));
                if ok {
                    emit(x, y);
                }
            }
        }
    }
}

#[derive(Clone, Copy)]
pub(super) enum Spec<'a> {
    Narrow(I, &'a [u8]),
    Reset(&'a str),
}
pub(super) fn parse(s: &str) -> (I, Option<Spec<'_>>) {
    if let Some(p) = s.strip_prefix('z') {
        return (4, Some(Spec::Reset(p)));
    }
    let end = s.bytes().take_while(|c| c.is_ascii_digit()).count();
    let width = s[..end].parse().unwrap();
    let phases = &s.as_bytes()[end..];
    if phases.is_empty() {
        return (width, None);
    }
    assert!(width <= 64 && phases.iter().all(|b| b"sjm".contains(b)));
    (3 * phases.len(), Some(Spec::Narrow(width, phases)))
}

impl Spec<'_> {
    pub(super) fn survivors(self, i: &Input, r: &Relation, mode: u8) -> Vec<I> {
        assert!(mode < 4);
        match self {
            Spec::Narrow(width, phases) => i.sweep(0, mode, |pin| {
                angle_support::narrow(
                    catalog(),
                    pin,
                    width,
                    phases,
                    |cols| initial(i, r, cols),
                    |f| arcs(i, r, f),
                )
            }),
            Spec::Reset(p) => {
                assert_eq!(mode, 2);
                i.sweep(4, mode, |pin| {
                    angle_support::probe_reset(
                        catalog(),
                        pin,
                        |xs| i.base(xs, Some(r)),
                        warm(p, i.ix.len()),
                    )
                })
            }
        }
    }
}

// Cost knob: stop at prefixes of the warm reset schedule.
// E.g. z4,800,3,1300,2 uses 4 warm sweeps below size 800,
// then 3 below size 1300, then 2.
fn warm(spec: &str, size: I) -> I {
    let mut ns = spec.split(',').map(|x| x.parse::<I>().unwrap());
    loop {
        let k = ns.next().unwrap();
        if ns.next().is_none_or(|t| size < t) {
            return k;
        }
    }
}
