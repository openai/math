//! Packetized obligations for fixed Band arc instances.
//!
//! For each shape we have edges and packets. To prove: for every
//! packet and edge (of same shape), at least one waiver applies.
//! Edges specify a label for each waiver kind; packets specify the
//! sets of covered labels as bitmaps.

use crate::relational_algebra::{Bv, Column, Proof, Table, Thm, Tm, bits};
use std::{array::from_fn, cell::OnceCell, collections::HashMap};

const B: usize = 6;
const W: usize = 1 << B;

pub struct Shape<const D: usize> {
    pub edges: Vec<[usize; D]>,
    /// Label universe size, in 64-bit words, per kind.
    pub words: [usize; D],
    pub packets: Vec<[Vec<u64>; D]>,
}

/// Global edge and packet order: concatenate shapes.
pub struct Cover<const D: usize> {
    edge: Table,
    packet: Table,
    kinds: [Kind; D],
    cert: OnceCell<Thm>,
}

struct Kind {
    label: Table,  // edge → label
    offset: Table, // packet → offset into data
    data: Table,   // flat words
    words: Table,  // shape → word count
}

fn nat_table(w: usize, it: impl IntoIterator<Item = usize>) -> Table {
    let mut c = Column::new(w);
    for i in it {
        c.push(&Bv::new(w, i));
    }
    Table::intern(c)
}

fn bit(x: Tm, i: Tm) -> Tm {
    x.lshr(i).resize(1)
}

impl<const D: usize> Cover<D> {
    pub fn new(shapes: Vec<Shape<D>>) -> Self {
        let ix = |count: fn(&Shape<D>) -> usize| {
            nat_table(
                bits(shapes.len()),
                shapes.iter().enumerate().flat_map(|(i, s)| std::iter::repeat_n(i, count(s))),
            )
        };
        let edge = ix(|s| s.edges.len());
        let packet = ix(|s| s.packets.len());
        let kinds = from_fn(|j| {
            let w = bits(shapes.iter().map(|s| s.words[j]).max().unwrap_or(0));
            let words = nat_table(w, shapes.iter().map(|s| s.words[j]));
            let mut labels = Column::new(w + B);
            let mut data = Column::new(W);
            let mut dict = HashMap::<&[u64], usize>::new();
            let mut offsets = vec![];
            for s in &shapes {
                for e in &s.edges {
                    assert!(e[j] / W < s.words[j]);
                    labels.push(&Bv::new(w + B, e[j]));
                }
                for p in &s.packets {
                    assert_eq!(p[j].len(), s.words[j]);
                    offsets.push(*dict.entry(&p[j]).or_insert_with(|| {
                        let i = data.len();
                        for &x in &p[j] {
                            data.push(&Bv::new(W, x as usize));
                        }
                        i
                    }));
                }
            }
            Kind {
                words,
                label: Table::intern(labels),
                offset: nat_table(bits(data.len()), offsets),
                data: Table::intern(data),
            }
        });
        Self { edge, packet, kinds, cert: OnceCell::new() }
    }

    pub fn nedges(&self) -> usize {
        self.edge.n()
    }
    pub fn npackets(&self) -> usize {
        self.packet.n()
    }
    pub fn edge_shape(&self, e: Tm) -> Tm {
        self.edge.row(e)
    }
    pub fn packet_shape(&self, pkt: Tm) -> Tm {
        self.packet.row(pkt)
    }

    pub fn label_w(&self, j: usize) -> usize {
        self.kinds[j].label.w()
    }
    pub fn label(&self, e: Tm, j: usize) -> Tm {
        self.kinds[j].label.row(e)
    }
    pub fn words(&self, shape: Tm, j: usize) -> Tm {
        self.kinds[j].words.row(shape)
    }
    pub fn offset(&self, pkt: Tm, j: usize) -> Tm {
        self.kinds[j].offset.row(pkt)
    }
    pub fn bitmaps(&self, j: usize) -> Table {
        self.kinds[j].data
    }

    pub fn bitmap(&self, ptr: Tm, j: usize, block: Tm) -> Tm {
        self.bitmaps(j).row(ptr.add(block.resize(ptr.w())))
    }

    pub fn waives(&self, ptr: Tm, j: usize, label: Tm) -> Tm {
        assert_eq!(label.w(), self.label_w(j));
        bit(self.bitmap(ptr, j, label.extract(B, label.w() - B)), label.resize(B))
    }

    fn test(&self, e: Tm, pkt: Tm, j: usize) -> Tm {
        self.waives(self.offset(pkt, j), j, self.label(e, j))
    }

    /// Derive contradiction. Requires:
    /// - e and pkt below bounds
    /// - edge_shape(e) known equal packet_shape(pkt)
    /// - waives(offset(pkt,j), j, label(e,j)).not() known for each j.
    pub fn covered(&self, p: &mut Proof, e: Tm, pkt: Tm) {
        let x = Tm::index(self.nedges());
        let y = Tm::var(bits(self.npackets()), 1);
        let cert = *self.cert.get_or_init(|| {
            let mut hs = vec![
                x.below(self.nedges()),
                y.below(self.npackets()),
                self.edge_shape(x).eqb(self.packet_shape(y)),
            ];
            hs.extend((0..D).map(|j| self.test(x, y, j).not()));
            let mut q = Proof::new(&hs);
            self.refute(&mut q, x, y);
            q.prove(Tm::bool(false))
        });
        p.learn(cert, |z| {
            if z == x {
                e
            } else {
                assert_eq!(z, y);
                pkt
            }
        });
        assert!(p.contradiction());
    }
}
mod partition;
mod rotate;
