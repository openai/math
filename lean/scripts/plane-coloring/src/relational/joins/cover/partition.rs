//! Keep the final checks in moderate row ranges. Otherwise a
//! single (unpartitionable) column could force heavy spill costs.

use super::*;

const TARGET: usize = 1_300_000;

#[derive(Clone, Copy)]
struct Span {
    start: usize,
    len: usize,
}

impl Span {
    fn local(self, p: &mut Proof, t: Table, x: Tm, bound: Option<(usize, bool)>) -> Tm {
        if self.len == t.n() {
            return x;
        }
        let y = Tm::index(t.n());
        let mut hs = vec![];
        if let Some((cut, left)) = bound {
            let low = t.row(y).ult(Tm::nat(t.w(), cut));
            hs.push(if left { low } else { low.not() });
        }
        // With shape threshold, the check proves both bounds.
        // Otherwise we're splitting on row position; one bound at the
        // cut is already known and we check just the outside bound.
        if bound.is_some() || self.start == 0 {
            p.check_at(t.n(), x, &hs, y.ult(Tm::nat(y.w(), self.start)).not());
        }
        if bound.is_some() {
            p.check_at(t.n(), x, &hs, y.ult(Tm::nat(y.w(), self.start + self.len)));
        }
        p.local_index(x, self.start, self.len)
    }

    fn restrict(self, p: &mut Proof, t: Table, i: Tm) -> Table {
        if self.len == t.n() {
            return t;
        }
        let k = t.bits();
        let x = Tm::index(self.len).resize(k).add(Tm::nat(k, self.start));
        let v = Table::map(self.len, t.row(x));
        p.unfold(v, i);
        v
    }
}

enum Cut {
    Shape { shape: usize, packets: usize, edges: usize },
    Packet(usize),
}

// Tables sorted by shape; choose balanced cut.
// Weight final join rows; add tile work fractionally.
fn counts(shapes: usize, t: Table) -> Vec<usize> {
    let mut v = vec![0; shapes];
    for id in t.data().iter() {
        v[id.to_usize()] += 1;
    }
    v
}

impl<const D: usize> Cover<D> {
    fn split(&self) -> Option<Cut> {
        if self.npackets() == 0 || self.nedges() == 0 {
            return None;
        }
        let sizes = self.kinds.first()?;
        let n = sizes.words.n();
        let mut words = vec![0; n];
        for k in &self.kinds {
            for (u, w) in words.iter_mut().zip(k.words.data().iter()) {
                *u += w.to_usize();
            }
        }
        let a = counts(n, self.packet);
        let b = counts(n, self.edge);
        let weight = |i: usize| {
            let tile = if b[i] > 0 { W * words[i] } else { 0 };
            a[i] + b[i] + a[i].div_ceil(W) * (b[i] + tile / 2)
        };
        let total = (0..n).map(weight).sum::<usize>();
        if total <= TARGET {
            return None;
        }

        let mut best = 0;
        let mut choice = None;
        let (mut w, mut packets, mut edges) = (0, 0, 0);
        for shape in 0..n {
            let score = (total - w).min(w);
            if score > best {
                best = score;
                choice = Some(Cut::Shape { shape, packets, edges });
            }
            w += weight(shape);
            packets += a[shape];
            edges += b[shape];
        }
        // A single heavy shape: split on packets at a page boundary.
        choice.or_else(|| (packets > W).then(|| Cut::Packet((packets.div_ceil(W) / 2) * W)))
    }

    pub(super) fn refute(&self, p: &mut Proof, e: Tm, packet: Tm) {
        let Some(cut) = self.split() else {
            return self.check(p, e, packet);
        };
        let cmp = |t: Tm, c| t.ult(Tm::nat(t.w(), c));
        let pred = match cut {
            Cut::Shape { shape, .. } => cmp(self.edge_shape(e), shape),
            Cut::Packet(c) => cmp(packet, c),
        };
        let prove = |p: &mut Proof, left| {
            let half =
                |n, c| if left { Span { start: 0, len: c } } else { Span { start: c, len: n - c } };
            let (q, r, bound) = match cut {
                Cut::Shape { shape, packets, edges } => (
                    half(self.nedges(), edges),
                    half(self.npackets(), packets),
                    Some((shape, left)),
                ),
                Cut::Packet(c) => {
                    (Span { start: 0, len: self.nedges() }, half(self.npackets(), c), None)
                }
            };
            let x = q.local(p, self.edge, e, bound);
            let y = r.local(p, self.packet, packet, bound);
            let sub = Self {
                edge: q.restrict(p, self.edge, x),
                packet: r.restrict(p, self.packet, y),
                kinds: self.kinds.each_ref().map(|k| Kind {
                    label: q.restrict(p, k.label, x),
                    offset: r.restrict(p, k.offset, y),
                    data: k.data,
                    words: k.words,
                }),
                cert: OnceCell::new(),
            };
            sub.covered(p, x, y);
        };

        let mut a = p.clone();
        a.assume(pred);
        prove(&mut a, true);
        p.refute(&a);
        prove(p, false);
    }
}
