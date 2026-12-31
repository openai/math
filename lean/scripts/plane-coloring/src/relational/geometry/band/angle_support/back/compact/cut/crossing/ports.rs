//! Filter candidate sets by both static port constraints via bitmap tiles.
//!
//! Fix a unit (spine and zone of y). At each port, requests have an anchor
//! pipe `q`, gap `d`, and active flag. We make bitmaps of compatibility with
//! rays y: row major by ray, then rotate 64x64 tiles to get row major by
//! request. Only candidate rays occur. We then intersect both compatibility
//! bitmaps with the candidate sets.
//!
//! The invariant under the challenge hypothesis: the actual ray's bit
//! is set, for each of these bitmaps. Thus also set after intersection.

use super::*;
use crate::relational_algebra::bits;

#[derive(Clone, Copy)]
pub(super) struct Data {
    pub unit: Tm,
    pub x: Tm,
    pub y: Tm,
    pub has: Tm,
    pub d: Tm,
    /// Candidate set index.
    pub a: Tm,
}

fn bit(w: Tm, j: Tm) -> Tm {
    w.lshr(j).resize(1)
}

fn table(w: usize, v: &[usize]) -> Table {
    Table::intern(Column::from_fn(w, v.len(), |j| Bv::new(w, v[j])))
}

/// Split domain into blocks of up to 64 rays (within each unit).
struct Domain {
    rays: Rel,
    block: Tm,
    row: Tm,
    starts: Vec<usize>, // unit → range of blocks (prefix sums)
}

impl Domain {
    /// Index active rays by unit, clustering by palette. The input contains
    /// candidate set -> palette edges, and (palette, ray).
    fn new(
        e: &mut Engine,
        v: Data,
        palette: Tm,
        colours: &Rel,
        rays: &Rel,
    ) -> Step<(Self, Rel, Tm)> {
        let active = e.distinct(colours, &[palette])?;
        let ys = e.join(&active, rays, &[palette])?;
        let (id, ys, rays) = e.index_keys(&ys, &[v.y, v.unit])?;

        let mut sizes = vec![0usize; 1 << v.unit.w()];
        for u in rays.data()[1].iter() {
            sizes[u.to_usize()] += 1;
        }
        let mut first = vec![usize::MAX; rays.n()];
        let rows = e.select(&ys, &[id, palette])?.data();
        for (i, p) in rows[0].iter().zip(rows[1].iter()) {
            let f = &mut first[i.to_usize()];
            *f = (*f).min(p.to_usize());
        }

        let mut block = vec![0; rays.n()];
        let mut row = block.clone();
        let (mut offset, mut n) = (0, 0);
        let mut starts = vec![];
        for size in sizes {
            starts.push(n);
            let mut ids = (offset..offset + size).collect::<Vec<_>>();
            offset += size;
            ids.sort_by_key(|&i| first[i]);
            for (j, i) in ids.into_iter().enumerate() {
                block[i] = n + j / 64;
                row[i] = j % 64;
            }
            n += size.div_ceil(64);
        }
        starts.push(n);
        let block = table(bits(n), &block).row(id);
        let row = table(6, &row).row(id);
        let dom = Self { rays, block, row, starts };
        let b = dom.bit();

        // Palette masks within each block.
        let (pi, ys, pieces) = e.index_keys(&ys, &[block, palette])?;
        let marks = {
            let mut m = vec![0usize; pieces.n()];
            let rows = e.select(&ys, &[pi, b])?.data();
            for (i, k) in rows[0].iter().zip(rows[1].iter()) {
                m[i.to_usize()] |= 1 << k.to_usize();
            }
            table(64, &m).row(pi)
        };
        e.learn(&ys, bit(marks, b))?;

        // Candidate masks (union of palette masks).
        let parts = e.join(colours, &pieces, &[palette])?;
        let (ci, parts, words) = e.index_keys(&parts, &[block, v.a])?;
        let mask = {
            let mut m = vec![0usize; words.n()];
            let rows = e.select(&parts, &[ci, marks])?.data();
            for (i, p) in rows[0].iter().zip(rows[1].iter()) {
                m[i.to_usize()] |= p.to_usize();
            }
            table(64, &m).row(ci)
        };
        e.learn(&parts, marks.and(mask).eqb(marks))?;
        e.proof().mask_and(marks, mask, b);
        assert!(e.proof().knows(bit(mask, b)));
        Ok((dom, words, mask))
    }

    /// Bit index within a block, in output orientation.
    fn bit(&self) -> Tm {
        self.row.not()
    }
}

/// Packet requests within each unit. Siblings (only d varying)
/// always in same packet.
struct Group {
    range: std::ops::Range<usize>, // request indexes
    packet: usize,
    sel: usize, // lane mask
}

struct Layout {
    groups: Vec<Group>,
    request_group: Vec<usize>,
    lanes: Vec<usize>,
    packet_unit: Vec<usize>,
}

impl Layout {
    fn new(requests: &Rel) -> Self {
        // columns d, has, q, unit, id; sorted last meaningful column high
        let c = requests.data();
        let mut out =
            Self { groups: vec![], request_group: vec![], lanes: vec![], packet_unit: vec![] };
        let mut j = 0;
        let mut lane = 64;
        while j < requests.n() {
            let same = |k: usize| (1..4).all(|i| c[i].get(j) == c[i].get(k));
            let mut end = j + 1;
            while end < requests.n() && same(end) {
                end += 1;
            }
            let unit = c[3].get(j).to_usize();
            let n = end - j;
            if lane + n > 64 || out.packet_unit.last() != Some(&unit) {
                out.packet_unit.push(unit);
                lane = 0;
            }
            let mut sel = 0;
            for _ in 0..n {
                out.request_group.push(out.groups.len());
                out.lanes.push(lane);
                sel |= 1usize << lane;
                lane += 1;
            }
            out.groups.push(Group { range: j..end, packet: out.packet_unit.len() - 1, sel });
            j = end;
        }
        out
    }

    /// Tile index as global block index plus packet-dependent offset.
    fn tiles(&self, packet: Tm, dom: &Domain) -> (Tm, usize) {
        let mut n = 0usize;
        let offsets: Vec<_> = self
            .packet_unit
            .iter()
            .map(|&u| {
                let x = n.wrapping_sub(dom.starts[u]);
                n += dom.starts[u + 1] - dom.starts[u];
                x
            })
            .collect();
        // rotate_tiles expects this padding.
        while bits(n) != bits(n + 1) {
            n += 1;
        }
        let w = bits(n);
        let offsets: Vec<_> = offsets.into_iter().map(|x| x & ((1 << w) - 1)).collect();
        (table(w, &offsets).row(packet).add(dom.block.resize(w)), n)
    }
}

/// Compatibility at one port.
fn port(
    e: &mut Engine,
    i: &Instance,
    v: Data,
    jobs: &Rel,
    dom: &Domain,
    side: bool,
) -> Step<(Rel, Tm)> {
    let Data { unit, x, y, d, has, .. } = v;
    let q = |x| i.scalars["Raw.q"].at(&[x, Tm::bool(side)]);
    let (qx, qy) = (q(x), q(y));
    let gaps = i.scalars["AC.dyad"].at(&[qx, qy]);
    let (req, jobs, requests) = e.index_keys(jobs, &[d, has, qx, unit])?;
    let l = Layout::new(&requests);
    let group = table(bits(l.groups.len()), &l.request_group).row(req);
    let packets: Vec<_> = l.groups.iter().map(|g| g.packet).collect();
    let sels: Vec<_> = l.groups.iter().map(|g| g.sel).collect();
    let packet = table(bits(l.packet_unit.len()), &packets).row(group);
    let sel = table(64, &sels).row(group);
    let lane = table(6, &l.lanes).row(req);

    // Base entries: packet × y-pipe value at the port, in this unit.
    let packets = e.distinct(&requests, &[packet, unit])?;
    let (value, rays, values) = e.index_keys(&dom.rays, &[qy, unit])?;

    let base = e.join(&packets, &values, &[unit])?;
    let index_col = Column::from_fn(bits(base.n()), base.n(), |j| Bv::new(bits(base.n()), j));
    let (entry, base) = e.decorate(&base, index_col);

    // For each (group in packet, value), the gap mask. Assemble
    // the word of compatible requests.
    let groups = e.distinct(&requests, &[group, qx, packet])?;
    let raw = e.join(&base, &groups, &[packet])?;
    let raw = e.select(&raw, &[entry, group, gaps])?;
    let word = {
        let mut data = vec![0usize; base.n()];
        let cols = requests.data();
        let rows = raw.data();
        for j in 0..raw.n() {
            let dst = rows[0].get(j).to_usize();
            let g = &l.groups[rows[1].get(j).to_usize()];
            let m = rows[2].get(j).to_usize();
            for r in g.range.clone() {
                if cols[1].get(r).to_usize() == 0 || (m >> cols[0].get(r).to_usize()) & 1 != 0 {
                    data[dst] |= 1 << l.lanes[r];
                }
            }
        }
        table(64, &data).row(entry)
    };

    // Verify the selected lane is set. A group typically sees
    // few (gap mask, response on this group's lanes) variants.
    let view = word.and(sel);
    let variants = e.distinct(&raw, &[gaps, view, group])?;
    let check = e.join(&variants, &requests, &[group])?;
    let check = e.select(&check, &[gaps, d, has, view, lane])?;
    let legal = check.pos(2).not().or(bit(check.pos(0), check.pos(1)));
    let h = e.assert_pos(&check, legal.not().or(bit(check.pos(3), check.pos(4))));
    e.record(h)?;
    // A miss would imply has, and an illegal gap. This violates
    // E.pair_port. (Use cone contradiction.)
    e.branch(bit(view, lane).not(), |e| e.touch(&[]))?;
    e.proof().mask_and(word, sel, lane);
    assert!(e.proof().knows(bit(word, lane)));

    // Broadcast to rays, then rotate the tiles.
    let (tile, n) = l.tiles(packet, dom);
    let index = tile.app(dom.row);
    let spread = e.join(&base, &rays, &[value])?;
    let spread = e.select(&spread, &[tile, dom.row, word])?;
    let matrix = {
        let mut m = vec![0; (n + 1) * 64];
        let cols = spread.data();
        for j in 0..spread.n() {
            let t = cols[0].get(j).to_usize();
            let r = cols[1].get(j).to_usize();
            m[t * 64 + r] = cols[2].get(j).to_usize();
        }
        table(64, &m)
    };
    let t = spread.pos(0);
    let addr = t.app(spread.pos(1));
    e.assert_pos(&spread, t.below(n).and(matrix.row(addr).eqb(spread.pos(2))));
    assert!(e.proof().equal(matrix.row(index), word));
    let rot = e.proof().rotate_tiles(matrix, n, tile, dom.row, lane);
    let answer = rot.row(tile.app(lane));
    assert!(e.proof().knows(bit(answer, dom.bit())));

    Ok((jobs, answer))
}

/// Filter all jobs, providing new candidate set index and count,
/// jobs extended for locating that index, and candidate memberships.
pub(super) fn both(
    e: &mut Engine,
    i: &Instance,
    v: Data,
    jobs: &Rel,
    palette: Tm,
    colours: &Rel,
    rays: &Rel,
) -> Step<(Tm, usize, Rel, Rel)> {
    let Data { a, x, y, d, has, unit } = v;
    let (dom, words, initial) = Domain::new(e, v, palette, colours, rays)?;
    let b = dom.bit();
    let (task, left, tasks) = e.index_keys(jobs, &[d, has, x, a, unit])?;
    let n = tasks.n();
    let (tasks, p) = port(e, i, v, &tasks, &dom, false)?;
    let (tasks, q) = port(e, i, v, &tasks, &dom, true)?;

    let pq = p.and(q);
    let output = initial.and(pq);
    e.proof().mask_and(p, q, b);
    e.proof().mask_and(initial, pq, b);
    e.proof().mask_zero(64, b);
    assert!(e.proof().knows(bit(output, b)));

    // Sparse output word dictionary and set classes.
    let raw = e.join(&tasks, &words, &[a])?;
    let raw = e.select(&raw, &[task, dom.block, output])?;
    let z = Tm::zero(64);
    e.branch(output.eqb(z), |_| Ok(()))?;
    let kept = e.retain(&raw, &[raw.pos(2).eqb(z).not()])?;
    let (code, kept, pieces) = e.index_keys(&kept, &[output, dom.block])?;
    let (out, num, chunks) = e.split_index(&kept, task, n, &[code])?;

    // Unpack.
    let rows = e.expand_mask(&pieces, output, b)?;
    let rows = e.join(&rows, &dom.rays, &[dom.block, b])?;
    let sets = e.join(&chunks, &rows, &[code])?;
    Ok((out, num, left, e.select(&sets, &[y, out])?))
}
