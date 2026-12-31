//! Colors, masks and payoffs associated to corners and square faces.

use super::*;

pub(super) fn color_at(t: I, i: I) -> Color {
    1 << (i % (4 + t))
}

pub(super) fn wall(t: I, a: Pipe) -> I {
    let mut w = 0;
    if a.on() {
        for i in 0..4 + t {
            let m = color_at(t, i) + color_at(t, i + 1);
            if a.pal() & m == m && (a.near & m).count_ones() == 1 {
                w |= 1 << i;
            }
        }
    }
    w
}

pub(super) fn icons(t: I) -> I {
    if t == D { 4 } else { 10 }
}

pub(super) fn triple(t: I, k: I) -> Color {
    let j = k / 2;
    let x = if t == D { 5 | (16 << j) } else { 32 | color_at(t, j) | color_at(t, j + 2) };
    if k % 2 == 0 { x } else { x ^ 63 }
}

pub(super) fn pay(t: I, a: Pipe, k: I) -> bool {
    if !a.on() || wall(t, a) != 0 {
        return false;
    }
    let x = triple(t, k);
    if a.pal() & x != x {
        return false;
    }
    match a.t {
        S => (a.g.color(3) & !x) != 0,
        T => true,
        _ if t == P => a.hot != 0 && (a.l | a.r) & !x != 0,
        _ => a.id == 30 || a.id == 29 && a.hot == 0,
    }
}

pub(super) type Six = [I; 6];

pub(super) fn sext(a: &Table, m: [Mask; 6], mut f: impl FnMut(&Six)) {
    fn go(a: &Table, y: &mut Six, i: I, m: &[Mask; 6], f: &mut impl FnMut(&Six)) {
        if i == 6 {
            return f(y);
        }
        let mut z = m[i];
        for j in 0..i {
            z.cut(&a[y[j]][2 * (i - j)]);
        }
        for p in z.iter() {
            y[i] = p;
            go(a, y, i + 1, m, f);
        }
    }
    go(a, &mut [0; 6], 0, &m, &mut f);
}

pub(super) type Emblem = (I, I, I);

pub(super) fn emblem(t: I, a: Pipe) -> Vec<(I, Emblem)> {
    let mut v = vec![];
    for k in 0..icons(t) {
        if !pay(t, a, k) {
            continue;
        }
        let r = triple(t, k);
        let lobe = a.near & r;
        let sign = if t == P {
            0
        } else if (a.l | a.r) & 15 == 0 {
            ((a.r & r) > 0) as I
        } else {
            ((a.l & 15) > 0) as I
        };
        v.push((k, (lobe, sign, 0)));
    }
    for i in bits(wall(t, a) as u64) {
        if t == P {
            v.push((10 + i, (a.l, a.r, a.near & color_at(t, i))));
        } else {
            let j = (i + if a.near & (1 << i) != 0 { 3 } else { 1 }) % 4;
            v.push((4 + j % 2, (a.l, a.r, j)));
        }
    }
    v.sort();
    v.dedup();
    v
}

pub(super) fn payspair(c: Corner) -> bool {
    let t = c.t;
    t < 2 && (0..icons(t)).any(|i| pay(t, pipe(t, c.p[0]), i) && pay(t, pipe(t, c.p[1]), i ^ 1))
}

pub(super) fn bright(s: &Square) -> bool {
    let mut yes = false;
    s.each(|u, c, _| {
        if payspair(c) && s.corner(u ^ 1).t == T && s.corner(u ^ 2).t == T {
            yes = true;
        }
    });
    yes
}

pub(super) fn faces(x: I, y: I, g: G) -> bool {
    let side = |x, y, h: G| {
        (0..4 + x).any(|j| (!h.color(PAL[y]) & 63) & !(color_at(x, j) | color_at(x, j + 1)) == 0)
    };
    side(x, y, g) && side(y, x, g.inv())
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) struct Bow {
    pub(super) p: [I; 2],
    pub(super) d: I,
}

pub(super) fn bow(p: I, d: I, q: I) -> Bow {
    if (d, p) <= (neg(d), q) { Bow { p: [p, q], d } } else { Bow { p: [q, p], d: neg(d) } }
}

pub(super) fn spot(s: &Square, u: I) -> Option<I> {
    let d = s.gap(u);
    if d == 0 {
        return (s.corner(u ^ 1).t < T).then(|| u ^ 1);
    }
    (d != 6
        && s.c[u ^ 3].map_or(false, |y| {
            y.t < T
                && y.p.iter().all(|&p| pipe(y.t, p).on())
                && faces(s.corner(u).t, y.t, s.corner(u).g.inv().mul(y.g))
        }))
    .then(|| u ^ 3)
}

pub(super) fn delta(x: I, y: I) -> I {
    (y + 24 - x) % 24
}

pub(super) fn dy(x: I, y: I) -> I {
    let d = delta(x, y);
    d / 4 * 2 + I::from(d % 4 != 0)
}

pub(super) fn less(c: [I; 2], d: [I; 2]) -> bool {
    // open intersection cap
    delta(c[0], d[0]) < delta(c[0], c[1]) || delta(d[0], c[0]) < delta(d[0], d[1])
}

pub(super) fn cap(x: [I; 2]) -> [I; 2] {
    if x[0] != x[1] { x } else { [(x[0] + 20) % 24, (x[0] + 4) % 24] }
}

pub(super) type Table4 = Vec<Vec<Vec<([I; 2], [I; 2], [[I; 2]; 2])>>>;

pub(super) fn dirs4() -> Table4 {
    let mut z = vec![vec![vec![]; 12]; 12];
    let mut seen = Bag::new();
    for a in 0..24 {
        for b in 0..24 {
            for c in 0..24 {
                let (x, y) = ([0, a], [b, c]);
                let d = dy(0, a);
                let e = dy(b, c);
                let m = x.map(|p| y.map(|q| dy(p, q)));
                if seen.insert((d, e, m)) {
                    z[d][e].push((x, y, m));
                }
            }
        }
    }
    z
}
