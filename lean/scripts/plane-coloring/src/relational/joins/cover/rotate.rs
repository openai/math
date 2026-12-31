//! Coverage via rotating bitmap tiles.
//!
//! Align packets to pages of W. By transposing W×W tiles once,
//! get a single mask of W certifying a literal (kind and label)
//! across a page of packets. Thus the large final join, to check
//! coverage, has rows (page, edge).
use super::*;

#[derive(Clone, Copy)]
struct Pages {
    shape: Table,  // page → shape
    packet: Table, // page × lane → packet
    locate: Table, // packet → (page, lane)
}

impl Pages {
    fn new(packets: Table) -> Self {
        let n = packets.n();
        let v: Vec<_> = packets.data().iter().map(|x| x.to_usize()).collect();
        let mut first = 0;
        let mut loc = vec![];
        let mut shapes = vec![];
        let mut grid = vec![];
        for xs in v.chunk_by(|a, b| a == b) {
            for ys in xs.chunks(W) {
                loc.extend((0..ys.len()).map(|i| grid.len() + i));
                shapes.push(ys[0]);
                grid.extend((0..W).map(|i| first + i.min(ys.len() - 1)));
                first += ys.len();
            }
        }
        Self {
            locate: nat_table(bits(shapes.len()) + B, loc),
            shape: nat_table(packets.w(), shapes),
            packet: nat_table(bits(n), grid),
        }
    }

    fn find(self, p: &mut Proof, packets: Table, packet: Tm) -> (Tm, Tm) {
        let n = packets.n();
        let m = self.shape.n();
        assert!(m > 0);
        let pos = |x| {
            let y = self.locate.row(x);
            (y.extract(B, bits(m)), y.resize(B))
        };
        let x = Tm::index(n);
        let (q, r) = pos(x);
        p.check_at(
            n,
            packet,
            &[],
            Tm::all(&[
                q.below(m),
                self.shape.row(q).eqb(packets.row(x)),
                self.packet.row(q.app(r)).eqb(x),
            ]),
        );
        pos(packet)
    }
}

#[derive(Clone, Copy)]
struct Rot {
    base: Table,  // page → tile address offset (in tiles)
    label: Table, // edge → label (unchanged)
    data: Table,  // (tile, low label) → packed mask on page lanes (reversed)
}

fn address(base: Table, page: Tm, block: Tm) -> Tm {
    base.row(page).add(block.resize(base.w()))
}
fn halves(t: Tm) -> (Tm, Tm) {
    (t.extract(B, t.w() - B), t.resize(B))
}

impl Rot {
    fn mask(self, page: Tm, e: Tm) -> Tm {
        let (block, low) = halves(self.label.row(e));
        self.data.row(address(self.base, page, block).app(low))
    }
}

impl Kind {
    /// With a packet known at (page,r), and an edge e on the same shape:
    /// construct a Rot, learning bit of Rot::mask at !r is original test.
    fn rotate(&self, pages: Pages, p: &mut Proof, page: Tm, r: Tm, edges: Table, e: Tm) -> Rot {
        // Blocks (word positions) in concatenated shape order.
        // Exclude shapes with no edges.
        let mut live = vec![false; self.words.n()];
        let shape = edges.data();
        for s in shape.iter() {
            live[s.to_usize()] = true;
        }
        let counts: Vec<_> = self
            .words
            .data()
            .iter()
            .zip(live)
            .map(|(x, b)| if b { x.to_usize() } else { 0 })
            .collect();
        let mut offset = vec![];
        let mut total = 0;
        for &n in &counts {
            offset.push(total);
            total += n;
        }
        let block_shape = nat_table(
            edges.w(),
            counts.iter().enumerate().flat_map(|(s, &n)| std::iter::repeat_n(s, n)),
        );
        let block_index = nat_table(self.words.w(), counts.iter().flat_map(|&n| 0..n));
        let starts = nat_table(bits(total), offset);
        let global = |edge| {
            let block = halves(self.label.row(edge)).0;
            (block, starts.row(edges.row(edge)).add(block.resize(bits(total))))
        };
        let x = Tm::index(edges.n());
        let (block, index) = global(x);
        p.check_at(
            edges.n(),
            e,
            &[],
            Tm::all(&[
                index.below(total),
                block_shape.row(index).eqb(edges.row(x)),
                block_index.row(index).eqb(block),
            ]),
        );

        // Directory: one tile per page and same-shape block.
        let join = crate::relational_algebra::eqjoin(pages.shape, block_shape, usize::MAX).unwrap();
        let cursor = join.prove(p, page, global(e).1);
        let m = if bits(join.n()) != bits(join.n() + 1) { (join.n() + 1).max(2) } else { join.n() };
        let mut sum = 0;
        let base = nat_table(
            bits(m),
            pages.shape.data().iter().map(|s| {
                let start = sum;
                sum += counts[s.to_usize()];
                start
            }),
        );

        let x = Tm::index(join.n());
        let q = join.left().row(x);
        let raw = Table::map(join.n(), block_index.row(join.right().row(x)));
        let dest = address(base, q, raw.row(x));
        p.unfold(raw, cursor);
        p.check_at(join.n(), cursor, &[], dest.below(m).and(dest.resize(bits(join.n())).eqb(x)));
        let (target, low) = halves(self.label.row(e));
        let g = address(base, page, target);
        assert!(p.knows(g.below(m)));

        // Original orientation: read data bitmap per packet.
        let ptr = Table::map(
            pages.packet.n(),
            self.offset.row(pages.packet.row(Tm::index(pages.packet.n()))),
        );
        p.app_bound(page, r, pages.shape.n(), pages.packet.n());
        p.unfold(ptr, page.app(r));

        let n = (m + 1) * W;
        let (tile, row) = halves(Tm::index(n));
        let i = tile.resize(bits(join.n()));
        let offset = ptr.row(join.left().row(i).app(row));
        let input = Table::map(n, self.data.row(offset.add(raw.row(i).resize(offset.w()))));
        let data = p.rotate_tiles(input, m, g, r, low);
        p.unfold(input, g.app(r));
        Rot { base, label: self.label, data }
    }
}

fn union(ts: impl IntoIterator<Item = Tm>) -> Tm {
    ts.into_iter().reduce(Tm::or).unwrap_or(Tm::zero(W))
}

impl<const D: usize> Cover<D> {
    pub(super) fn check(&self, p: &mut Proof, e: Tm, packet: Tm) {
        if self.npackets() == 0 {
            p.check_at(0, packet, &[], Tm::bool(false));
            return;
        }
        let pages = Pages::new(self.packet);
        let (page, r) = pages.find(p, self.packet, packet);

        // All page-edge combinations. If none this already gives contradiction.
        let join = crate::relational_algebra::eqjoin(pages.shape, self.edge, usize::MAX).unwrap();
        let i = join.prove(p, page, e);
        if join.n() == 0 {
            p.check_at(0, i, &[], Tm::bool(false));
            return;
        }

        // Make the tiles.
        let tables = self.kinds.each_ref().map(|k| k.rotate(pages, p, page, r, self.edge, e));

        // Check: on each (page,edge), all bits covered.
        let x = Tm::index(join.n());
        let all = union(tables.map(|t| t.mask(join.left().row(x), join.right().row(x))));
        p.check_at(join.n(), i, &[], all.not().eqb(Tm::zero(W)));

        // Project to the bit in question.
        let vals = tables.map(|t| t.mask(page, e));
        let pos = r.not();
        p.mask_zero(W, pos);
        p.mask_not(union(vals), pos);
        vals.into_iter().reduce(|x, y| {
            p.mask_or(x, y, pos);
            x.or(y)
        });
        assert!(p.contradiction());
    }
}
