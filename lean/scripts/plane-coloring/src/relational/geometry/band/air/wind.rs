//! The endpoints of a cap lie on a translate of the angle grid whenever its relative angles are
//! realized on that grid.

use super::*;

/// Distance bits: <1, =1, (1,2), ≥2
fn chord(d: I) -> u8 {
    match d.min(neg(d)) {
        0 | 1 => 1,
        2 => 2,
        6 => 8,
        _ => 4,
    }
}

pub(super) fn radius(d: I) -> u8 {
    match d {
        0 | 4 => 2,
        5 => 1,
        1..=3 => 4,
        _ => panic!("invalid radius"),
    }
}

fn unit(d: I, x: [I; 2]) -> Option<I> {
    match d {
        0 => Some(x[0]),
        4 => Some((x[0] + 4) % 24),
        _ => None,
    }
}

/// Tips are at distance according to this mask.
fn gain(a: I, b: I, x: [I; 2], y: [I; 2]) -> u8 {
    if a == 6 || b == 6 {
        return 15;
    }
    let ca = cap(x);
    let cb = cap(y);
    let mut mask = 15;

    // Open intersection
    if less(ca, cb) || radius(a) + radius(b) < 4 {
        mask &= 7;
    }

    // Special tests when tip displacement unit
    let (u, v) = (unit(a, x), unit(b, y));
    for (w, c) in [(u, cb), (v, ca)] {
        if let Some(w) = w {
            mask &= if c.contains(&w) {
                2
            } else if delta(c[0], w) < delta(c[0], c[1]) {
                1
            } else {
                4 | 8
            };
        }
    }
    if let (Some(u), Some(v)) = (u, v) {
        mask &= chord(dy(u, v));
    }

    // Sums of two unit vectors
    for j in 0..2 {
        let p = chord(dy(ca[0], cb[j]));
        let q = chord(dy(ca[1], cb[1 - j]));
        if p + q < 4 {
            mask &= 7;
        }
        if ca[0] == cb[j] {
            mask &= q;
        }
        if ca[1] == cb[1 - j] {
            mask &= p;
        }
    }
    assert_ne!(mask, 0);
    mask
}

struct Cell {
    cross: [[I; 2]; 2],
    gain: u8,
}

type Cells = [[Vec<Cell>; 7]; 7];

fn cells() -> &'static Cells {
    static CELLS: OnceLock<Cells> = OnceLock::new();
    CELLS.get_or_init(|| {
        let z = dirs4();
        from_fn(|a| {
            from_fn(|b| {
                z[a][b]
                    .iter()
                    .map(|&(x, y, cross)| Cell { cross, gain: gain(a, b, x, y) })
                    .collect()
            })
        })
    })
}

pub(super) fn breeze(v: &VVert, a: Bow, b: Bow) -> u8 {
    let [[p, q], [r, s]] = a.p.map(|x| b.p.map(|y| v.a.gaps(x, y)));
    if [p, q, r, s].contains(&0) {
        return 0;
    }
    let mut m = 0;
    for c in &cells()[a.d][b.d] {
        let [[i, j], [k, l]] = c.cross;
        if p >> i & q >> j & r >> k & s >> l & 1 != 0 {
            m |= c.gain;
            if m == 15 {
                break;
            }
        }
    }
    m
}

pub(super) fn tests(mut f: impl FnMut([I; 6], I)) {
    for a in 0..=6 {
        for b in 0..=6 {
            for c in &cells()[a][b] {
                let [[p, q], [r, s]] = c.cross;
                for k in bits(c.gain as u64) {
                    f([a, b, p, q, r, s], k);
                }
            }
        }
    }
}
