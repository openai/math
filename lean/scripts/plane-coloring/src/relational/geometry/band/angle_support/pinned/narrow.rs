//! Restricted pinned test for fast job selection. Study only a few columns
//! of the pair relation, chosen to cover cheap marker witness sets. Goal:
//! find some of the cheapest-to-certify losses without spending time on
//! full analyses or finding expensive losses.
//!
//! A phase here should be dominated by three rounds of the pinned sweep:
//! * First round: selected columns at least have our serial or joint losses
//!   (we allow extra joint arcs), and meet losses among themselves.
//! * Second: lose any anchor failing the diagonal or missing a marker.
//! * Third: lose any other symbol now missing a marker whose remaining
//!   carriers are all among those columns (transpose).
//! * Also close unconditional serial trim.
//!
//! Not trusted. When a loss is used, it is proved from scratch via ordinary
//! Pin replay; the selector is not consulted.

use super::*;

type Bits = u64;
type Row = [Bits; 3];
const ZERO_ROW: Row = [0; 3];

/// Survivors. `init`: columns of initial pin
/// relation; `arcs`: emit allowed joint edges (adjacent pairs).
pub fn narrow(
    cat: &Catalog,
    pin: Pin,
    width: usize,
    phases: &[u8],
    init: impl FnOnce(&[usize]) -> Vec<Row>,
    arcs: impl FnOnce(&mut dyn FnMut(usize, usize)),
) -> Vec<usize> {
    let marks = Oblig::pin(cat, pin);
    let serial = serial_setup(cat, pin);
    let mut live = vec![true; pin.z.len()];

    let trim = |live: &mut [bool]| -> bool {
        trim_ways(serial.n, serial.w.iter().copied(), live);
        let mut need = marks.need;
        for (&l, &hit) in live.iter().zip(&marks.hit) {
            if l {
                need &= !hit;
            }
        }
        need == 0
    };
    if !trim(&mut live) {
        return vec![];
    }

    let cols = pick(width, &marks, &live);
    let mut c = Columns::new(live.len(), cols, init);
    c.tidy(&live);

    let mut first = None;
    let mut second = None;
    let mut arcs = Some(arcs);
    for &phase in phases {
        match phase {
            b's' => first.get_or_insert_with(|| Graph::serial(&serial)).sweep(&mut c),
            b'j' => {
                second.get_or_insert_with(|| Graph::joint(pin, arcs.take().unwrap())).sweep(&mut c)
            }
            b'm' => (),
            _ => panic!(),
        }
        c.reduce(&mut live, &marks);
        if !trim(&mut live) {
            return vec![];
        }
        c.tidy(&live);
    }

    (0..live.len()).filter(|&x| live[x]).collect()
}

// Cover cheap witness sets.
fn pick(width: usize, m: &Oblig, live: &[bool]) -> Vec<usize> {
    assert!(width <= 64);
    let mut cost = [0usize; 128];
    for (&l, &hit) in live.iter().zip(&m.hit) {
        if l {
            bits128(hit, |i| cost[i] += 1);
        }
    }
    let mut js = vec![];
    bits128(m.need, |i| js.push(i));
    js.sort_by_key(|&i| cost[i]);

    let mut chose = 0;
    let mut cols = vec![];
    for i in js {
        if cols.len() == width || cost[i] > width {
            break;
        }
        let bit = 1u128 << i;
        let n = cols.len();
        for (x, &hit) in m.hit.iter().enumerate() {
            if live[x] && hit & (bit | chose) == bit {
                cols.push(x);
                if cols.len() > width {
                    break;
                }
            }
        }
        if cols.len() > width {
            cols.truncate(n);
        } else {
            chose |= bit;
        }
    }
    cols.sort_unstable();
    cols
}

struct Columns {
    anchors: Vec<usize>,
    bit: Vec<Bits>,
    rows: Vec<Row>,
}
impl Columns {
    fn new(n: usize, anchors: Vec<usize>, init: impl FnOnce(&[usize]) -> Vec<Row>) -> Self {
        let mut bit = vec![0; n];
        for (i, &x) in anchors.iter().enumerate() {
            bit[x] = 1 << i;
        }
        let rows = init(&anchors);
        Columns { anchors, bit, rows }
    }

    fn tidy(&mut self, live: &[bool]) {
        let mut ok = 0;
        for &x in &self.anchors {
            if live[x] {
                ok |= self.bit[x];
            }
        }
        for (row, &l) in self.rows.iter_mut().zip(live) {
            let b = if l { ok } else { 0 };
            for y in row {
                *y &= b;
            }
        }
    }

    fn meet(&mut self) {
        for k in 0..3 {
            let mut a = [0; 64];
            for (w, &x) in a.iter_mut().zip(&self.anchors) {
                *w = self.rows[x][k];
            }
            transpose(&mut a);
            for (&x, b) in self.anchors.iter().zip(a) {
                self.rows[x][2 - k] &= b;
            }
        }
    }

    fn reduce(&mut self, live: &mut [bool], m: &Oblig) {
        self.meet();
        let mut seen = [0; 128];
        for (x, row) in self.rows.iter().enumerate() {
            let odd = row[PRE] | row[POST];
            let two = odd | (row[EQ] & !self.bit[x]);
            let all = odd | row[EQ];
            let hit = m.hit[x];
            bits128(hit & m.odd, |k| seen[k] |= odd);
            bits128(hit & m.twice, |k| seen[k] |= two);
            bits128(hit & !(m.twice | m.odd), |k| seen[k] |= all);
        }
        let mut ok = !0;
        bits128(m.need, |k| ok &= seen[k]);
        for &x in &self.anchors {
            live[x] &= self.rows[x][EQ] & self.bit[x] & ok != 0;
        }

        // Among live symbols, markers whose only carriers are anchors.
        let mut covered = m.need;
        let mut via = [0; 128];
        for (x, &l) in live.iter().enumerate() {
            if !l {
                continue;
            }
            if self.bit[x] == 0 {
                covered &= !m.hit[x];
            } else {
                bits128(m.hit[x], |k| via[k] |= self.bit[x]);
            }
        }
        for (x, row) in self.rows.iter().enumerate() {
            if !live[x] {
                continue;
            }
            let odd = row[PRE] | row[POST];
            let two = odd | (row[EQ] & !self.bit[x]);
            let all = odd | row[EQ];
            let mut l = true;
            bits128(covered & m.odd, |k| l &= via[k] & odd != 0);

            bits128(covered & m.twice, |k| l &= via[k] & two != 0);
            bits128(covered & !(m.odd | m.twice), |k| l &= via[k] & all != 0);
            live[x] = l;
        }
    }
}

// Same doubling as pinned sweeps; graph static to amortize over phases.
struct Graph {
    n: usize,
    edges: Vec<(usize, usize, Way)>,
    joint: bool,
}
impl Graph {
    fn serial(s: &Serial) -> Self {
        let edges = s.w.iter().enumerate().map(|(x, &w)| (x, x, w)).collect();
        Graph { n: s.n, edges, joint: false }
    }

    fn joint(pin: Pin, arcs: impl FnOnce(&mut dyn FnMut(usize, usize))) -> Self {
        let t = [pin.ends[0].t, pin.ends[1].t];
        let y = pin.joint.unwrap();
        let mut ids = [usize::MAX; 256];
        let mut alphabet = 0;
        let mut sig = |r, b| {
            let i = &mut ids[joint::sig(t, r, b)];
            if *i == usize::MAX {
                *i = alphabet;
                alphabet += 1;
            }
            *i
        };
        let sig: Vec<_> = y.iter().map(|&r| [sig(r, false), sig(r, true)]).collect();

        let mut n = 0;
        let mut keys = vec![usize::MAX; 6 * alphabet * alphabet];
        let mut edges = vec![];
        arcs(&mut |l, r| {
            let mut key = |slot, side: usize| {
                let code: usize = (slot * alphabet + sig[l][side]) * alphabet + sig[r][side];
                let i = &mut keys[code];
                if *i == usize::MAX {
                    *i = n;
                    n += 1;
                }
                *i
            };
            let end = y[l].end();
            let s = y[l].slot();
            let cell = (s + 5) % 6;
            let w =
                Way { a: key(cell, 0), b: key(if end { s } else { cell }, 1), end, vital: false };
            edges.push((l, r, w));
        });
        Graph { n, edges, joint: true }
    }

    fn sweep(&self, c: &mut Columns) {
        let mut f = vec![0; 2 * self.n];
        let mut b = f.clone();
        let mut links = vec![];
        let ok = |l: usize, r: usize| {
            !self.joint || ((c.bit[l] & !c.rows[r][EQ]) | (c.bit[r] & !c.rows[l][EQ])) == 0
        };
        for &(l, r, w) in &self.edges {
            if !ok(l, r) {
                continue;
            }
            for k in 0..3 {
                let bits = c.rows[l][k] & c.rows[r][k];
                let (i, j) = (w.src(k), w.dst(k));
                if k == EQ {
                    let seed = bits & c.bit[l];
                    f[j] |= seed;
                    b[i] |= seed;
                }
                if i != j && bits != 0 {
                    links.push((i, j, bits));
                }
            }
        }
        loop {
            let mut grow = 0;
            for &(i, j, z) in &links {
                let x = f[j];
                f[j] |= f[i] & z;
                grow |= x ^ f[j];
            }
            if grow == 0 {
                break;
            }
        }
        loop {
            let mut grow = 0;
            for &(i, j, z) in links.iter().rev() {
                let x = b[i];
                b[i] |= b[j] & z;
                grow |= x ^ b[i];
            }
            if grow == 0 {
                break;
            }
        }

        let mut left = vec![ZERO_ROW; c.rows.len()];
        let mut right = left.clone();
        for &(l, r, w) in &self.edges {
            if !ok(l, r) {
                continue;
            }
            for k in 0..3 {
                let bits = c.rows[l][k] & c.rows[r][k] & f[w.src(k)] & b[w.dst(k)];
                left[l][k] |= bits;
                right[r][k] |= bits;
            }
        }
        for (x, row) in c.rows.iter_mut().enumerate() {
            for k in 0..3 {
                row[k] = left[x][k] & right[x][k];
            }
        }
    }
}
