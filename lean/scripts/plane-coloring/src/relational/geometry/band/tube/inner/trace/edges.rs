//! Map requests failing initial mask to prior edge losses.

use super::*;

type Pair = [I; 2];
type Requests = BTreeMap<(I, I, I), Bits>;

/// Requests for raw shots, either in solo or duo group.
/// For duo we already know both solo masks permit the shot.
pub struct Reject {
    pin: Option<Bits>,
    solo: BTreeMap<(I, I), Bits>,
    duo: BTreeMap<(I, Pair), Bits>,
}

fn shift(requests: &mut Bits, mask: &Bits, dst: &mut Bits) -> bool {
    let mut left = 0;
    for ((x, &m), y) in requests.0.iter_mut().zip(&mask.0).zip(&mut dst.0) {
        *y |= *x & !m;
        *x &= m;
        left |= *x;
    }
    left == 0
}

impl Reject {
    pub fn new() -> Self {
        Self { pin: None, solo: BTreeMap::new(), duo: BTreeMap::new() }
    }

    pub fn assign(&mut self, g: &Grid, b: &Base, requests: &mut Bits) {
        let zero = || Bits::new(g.w.xs.len());
        if shift(requests, &g.pin, self.pin.get_or_insert_with(zero)) {
            return;
        }
        for u in 0..4 {
            if let Some(p) = b[u] {
                if shift(
                    requests,
                    &g.corner[u][p].mask,
                    self.solo.entry((u, p)).or_insert_with(zero),
                ) {
                    return;
                }
            }
        }
        for i in 0..4 {
            if let [Some(x), Some(y)] = ends(i).map(|u| b[u]) {
                let p = [x, y];
                if shift(requests, &g.bar[i][&p].mask, self.duo.entry((i, p)).or_insert_with(zero))
                {
                    return;
                }
            }
        }
        panic!("tube edge blocker unavailable");
    }

    pub fn finish(self, g: &Grid) -> (Requests, Vec<pins::Bad>) {
        let mut out = Requests::new();
        for ((u, p), mut m) in self.solo {
            for (h, a) in g.d.arcs().iter().enumerate() {
                if !m.any() {
                    break;
                }
                if let Some(r) = a.u.iter().position(|&v| v == u) {
                    assign(g, &mut m, &mut out, h, r, g.d.rows[h].h[r][p] as I);
                }
            }
            assert!(!m.any());
        }
        for ((i, p), mut m) in self.duo {
            if !m.any() {
                continue;
            }
            for (&h, &row) in g.w.arc[i].iter().zip(&g.bar[i][&p].rows) {
                assign(g, &mut m, &mut out, h, 2, row);
                if !m.any() {
                    break;
                }
            }
            assert!(!m.any());
        }
        out.retain(|_, b| b.any());
        let mut pin = vec![];
        if let Some(req) = self.pin {
            for i in req.iter() {
                let b = pins::bad(g.s, g.d, &g.w, i).unwrap();
                if !b.cheap(g.s) {
                    pin.push(b);
                }
            }
        }
        unique(&mut pin);
        (out, pin)
    }
}

fn assign(g: &Grid, m: &mut Bits, out: &mut Requests, h: I, kind: I, row: I) {
    let sp = g.d.arcs()[h].id;
    let l = &g.s.lanes[&sp];
    let pos = if kind == 2 { &l.j[&row].1 } else { &l.h[kind][&row].1 };
    let neg = out.entry((sp, kind, row)).or_insert_with(|| Bits::new(l.ids.len()));
    m.filter(|y| {
        let k = g.w.via[h][y] as I;
        if pos.get(k) {
            true
        } else {
            neg.add(k);
            false
        }
    });
}

pub fn tokens(req: Requests, snap: &Snap, rank: &Bv) -> Column {
    let mut col = Column::new(RANK_W + 7 + 2 * PORT + 32 + RAY);
    for ((sp, kind, row), ys) in req {
        let l = &snap.lanes[&sp];
        let [p, q] = if kind == 2 {
            l.j[&row].0.map(port)
        } else {
            let mut ends = book().sp[sp].map(|t| t.t); // roots
            ends[kind] = port(l.h[kind][&row].0);
            ends
        };
        let gate = (kind == 2 && l.gated) as I;
        let base = Bv::pack(&[rank.clone(), bv(7, sp), bv(PORT, p), bv(PORT, q), bv(32, gate)]);
        for y in ys.iter() {
            col.push(&bv(RAY, l.ids[y]).app(&base));
        }
    }
    col
}

pub fn pin_tokens(mut rows: Vec<pins::Bad>, snap: &Snap, rank: &Bv) -> Column {
    unique(&mut rows);
    Column::from_fn(RANK_W + 7 + 2 * PORT + 32 + RAY + 4 + RAY, rows.len(), |i| {
        let b = rows[i];
        let [p, q] = book().sp[b.sp].map(|t| t.t);
        let y = |i: I| bv(RAY, snap.lanes[&b.sp].ids[i]);
        Bv::pack(&[
            rank.clone(),
            bv(7, b.sp),
            bv(PORT, p),
            bv(PORT, q),
            bv(32, 0),
            y(b.x),
            bv(4, b.d),
            y(b.y),
        ])
    })
}
