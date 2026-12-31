use super::*;

/// Mark register of compulsory occurrences in this angular context. Up to
/// 64 caller marks, 24 zone marks, and 4*10 blocker disjunctions.
pub(super) struct Oblig {
    pub need: u128,
    pub hit: Vec<u128>,
    pub twice: u128,
    /// Require witness at odd gap if column anchored. Used for blockers and open zones.
    pub odd: u128,
}

/// Blocker requirements for type t. At least one letter of each pair must occur.
/// Repetitions intended.
pub(super) fn blockers(t: usize) -> Vec<(Color, Color)> {
    let diag = |i| color_at(t, i) | color_at(t, i + 2);
    match t {
        D => (0..2).map(|i| (diag(i), diag(i))).collect(),
        P => {
            let mut v = vec![];
            for i in 0..5 {
                for j in 0..i {
                    v.push((diag(j), diag(i)));
                }
            }
            v
        }
        T => vec![],
        S => vec![(3, 3)],
        _ => unreachable!(),
    }
}

impl Oblig {
    pub fn pin(cat: &Catalog, pin: Pin) -> Self {
        Self::new(cat, pin.n, pin.z, pin.ends, pin.marks)
    }

    pub fn node(cat: &Catalog, node: Node) -> Self {
        let t = node.t;
        let p: Vec<_> = (0..ty(t).p.len()).collect();
        Self::new(cat, 0, &[], &[End { t, p: &p, rev: false, track: None }], node.marks)
    }

    fn new(cat: &Catalog, n: usize, zones: &[Zone], ends: &[End], marks: Marks) -> Self {
        let len = marks.hit.len();
        let mut need = marks.all as u128;
        let twice = (marks.twice & marks.all) as u128;
        let mut odd = 0u128;
        let fresh: Vec<_> = (0..len)
            .map(|i| {
                (n == 0 || zones[i].layer % 2 == 0)
                    && ends.iter().all(|e| {
                        let p = e.p[i];
                        cat.quiet[e.t][p] == [short(p); 2]
                    })
            })
            .collect();
        let mut hit: Vec<_> = marks.hit.iter().map(|&h| (h & marks.all) as u128).collect();
        for z in 0..6 * n {
            let bit = 1u128 << (64 + z);
            need |= bit;
            if z / 6 % 2 == 0 {
                odd |= bit;
            }
        }
        if n != 0 {
            for (i, z) in zones.iter().enumerate() {
                if fresh[i] || z.layer % 2 != 0 {
                    hit[i] |= 1u128 << (64 + z.index());
                }
            }
        }
        for (r, e) in ends.iter().enumerate() {
            let mut hits = [0u128; 64];
            for (j, (l, m)) in blockers(e.t).into_iter().enumerate() {
                let bit = 1u128 << (88 + 10 * r + j);
                need |= bit;
                odd |= bit;
                hits[l] |= bit;
                hits[m] |= bit;
            }
            for i in 0..len {
                if fresh[i] {
                    hit[i] |= hits[pipe(e.t, e.p[i]).l];
                }
            }
        }
        Self { need, hit, twice, odd }
    }
}

pub(super) fn bits128(mut x: u128, mut f: impl FnMut(usize)) {
    while x != 0 {
        f(x.trailing_zeros() as usize);
        x &= x - 1;
    }
}
