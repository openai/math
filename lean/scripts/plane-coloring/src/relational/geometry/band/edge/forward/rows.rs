//! Row jobs. Shared dyad and marking computations.

use super::*;

/// One online unit of work on a nonempty row. Sorting by size helps
/// balance across threads.
pub(super) struct Work<'a> {
    pub half: Option<I>,
    pub rel: Option<&'a Relation>,
    pub k: L,
    pub row: &'a mut Bits,
    pub rays: &'a [Ray],
    pub ids: &'a [I],
    pub want: Option<&'a Bits>,
}

pub(super) fn jobs<'a>(ls: &'a mut [LaneX], select: &str, layers: &str) -> Vec<Work<'a>> {
    let (layers, max) = if let Some((l, m)) = layers.split_once('<') {
        (l, m.parse::<I>().unwrap())
    } else {
        (layers, I::MAX)
    };
    // j=: keep only ordered pairs. Useful on symmetric lanes.
    let ordered = layers == "j=";
    let layers = if ordered { "j" } else { layers };
    let mut result = vec![];
    for l in ls {
        if !selected(l, select) {
            continue;
        }

        let halves = match layers {
            "" => l.join.as_ref().is_none_or(|j| j.want.is_some()),
            "h" | "l" | "r" => true,
            "j" => false,
            _ => panic!("bad layer spec"),
        };
        if halves {
            for (r, h) in l.half.iter_mut().enumerate() {
                if (layers == "l" && r != 0) || (layers == "r" && r != 1) {
                    continue;
                }
                for (p, row) in h {
                    result.push(Work {
                        half: Some(r),
                        rel: l.rel.as_ref(),
                        k: L::half(l.id, r, *p),
                        row,
                        rays: &l.rays,
                        ids: &l.ids,
                        want: None,
                    });
                }
            }
        }
        if matches!(layers, "" | "j") {
            if let Some(j) = &mut l.join {
                for (p, row) in &mut j.rows {
                    if ordered && p[1].i < p[0].i {
                        continue;
                    }
                    result.push(Work {
                        half: None,
                        rel: l.rel.as_ref(),
                        k: L { sp: l.id, p: *p, want: j.want.is_some() },
                        row,
                        rays: &l.rays,
                        ids: &l.ids,
                        want: j.want.as_ref(),
                    });
                }
            }
        }
    }
    if max < I::MAX {
        result.retain(|w| w.row.count() < max);
    }
    result.sort_by_cached_key(|w| std::cmp::Reverse(w.row.count()));
    result
}

#[derive(Clone, Copy)]
pub(super) struct Data<'a> {
    pub a: &'a Dyads,
    pub tunes: Option<&'a [u32]>,
    pub dot: &'a [u32],
    pub twice: u32,
    pub marks: &'a [I],
}

pub(super) fn data<'a>(vs: &'a [VVert], roots: &'a [Dyads; 4], i: I) -> Data<'a> {
    let v = &vs[i];
    if v.live() {
        assert_eq!(v.n, v.marks.len());
        Data {
            a: &v.a,
            tunes: (v.t < T).then_some(&v.tunes),
            dot: &v.dot,
            twice: v.twice,
            marks: &v.marks,
        }
    } else {
        Data { a: &roots[i], tunes: None, dot: &[], twice: 0, marks: &[] }
    }
}

pub(super) struct Input<'a> {
    pub k: L,
    pub data: [Data<'a>; 2],

    pub ix: Vec<I>, // row-local to lane-local indices
    pub ray: Vec<Ray>,
    pub p: [Vec<I>; 2],

    // Challenges for compulsory readings.
    pub need: Vec<Need>,
    pub twice: u64,
    pub hit: Vec<u64>,
}

impl<'a> Input<'a> {
    pub fn new(
        k: L,
        data: [Data<'a>; 2],
        ix: Vec<I>,
        ray: Vec<Ray>,
        wanted: impl Fn(I) -> bool,
    ) -> Self {
        let sp = book().sp[k.sp];
        let p = from_fn(|r| {
            let perm = &ty(sp[r].t).perm[k.p[r].g.0];
            ray.iter().map(|y| perm[y.q[r]]).collect::<Vec<_>>()
        });
        let mut need = vec![];
        let mut twice = 0u64;
        let mut hit = vec![0u64; ix.len()];
        for r in 0..2 {
            let d = data[r];
            let shift = need.len();
            if d.marks.is_empty() {
                continue;
            }
            need.extend(d.marks.iter().map(|&m| mark(r, m)));
            twice |= (d.twice as u64) << shift;
            for (x, &q) in hit.iter_mut().zip(&p[r]) {
                *x |= (d.dot[q] as u64) << shift;
            }
        }
        if k.want {
            for (x, &i) in hit.iter_mut().zip(&ix) {
                *x |= (wanted(i) as u64) << need.len();
            }
            need.push(WANT);
        }
        assert!(need.len() < 64);
        Input { k, data, ix, ray, p, need, twice, hit }
    }

    pub fn all(&self) -> u64 {
        (1 << self.need.len()) - 1
    }
}

impl Work<'_> {
    pub fn input<'a>(&self, vs: &'a [VVert], roots: &'a [Dyads; 4]) -> Input<'a> {
        let ix: Vec<_> = self.row.iter().collect();
        let ray = select(self.rays, &ix);
        Input::new(self.k, self.k.p.map(|p| data(vs, roots, p.i)), ix, ray, |i| {
            self.want.unwrap().get(i)
        })
    }
}

/// Dyad entailment for one endpoint across a packet of anchors.
/// Columns index symbols y. To access compatible y's for a fixed query x
/// and phase comparison k, index by pipe at x and
///       (2*slot_x + 1 - k) mod 12.
/// This equals gap(y,x) + 2*slot_y (mod 12).
pub(super) struct Masks {
    a: Vec<[Set; 12]>,
    b: Vec<[Set; 12]>,
    pos: Vec<(I, I)>,
}

// Fill via grouping anchor labels (pipe and slot). Ray order often keeps
// same-slot groups together in packets.
pub(super) fn endpoint(
    d: &Dyads,
    rev: bool,
    queries: &[I],
    anchors: &[I],
    rays: &[Ray],
    pipes: &[I],
) -> (Vec<[Set; 12]>, Vec<I>) {
    let width = d.ps.len() + 1;
    let mut index = vec![usize::MAX; 6 * width];
    let mut groups: Vec<(I, I, Set)> = vec![];
    for (j, &y) in anchors.iter().enumerate() {
        let ord = d.ord[pipes[y]];
        let slot = rays[y].slot();
        let g = &mut index[ord * 6 + slot];
        if *g == usize::MAX {
            *g = groups.len();
            groups.push((ord, 2 * slot, Set::ZERO));
        }
        groups[*g].2.add(j);
    }

    // Dyads symmetric. Read transposed to have contiguous rows.
    let mut masks = vec![];
    index[..width].fill(usize::MAX);
    let mut pos = Vec::with_capacity(queries.len());
    for &x in queries {
        let ord = d.ord[pipes[x]];
        if index[ord] == usize::MAX {
            let mut block = [Set::ZERO; 12];
            let row = &d.mat[ord * width..];
            for &(i, shift, cols) in &groups {
                for k in bits(row[i] as u64) {
                    let ix = (shift + if rev { k } else { 12 - k }) % 12;
                    block[ix] = block[ix] | cols;
                }
            }
            index[ord] = masks.len();
            masks.push(block);
        }
        pos.push(index[ord]);
    }
    (masks, pos)
}

impl Input<'_> {
    pub fn masks(&self, queries: &[I], anchors: &[I]) -> Masks {
        let f = |r: I| {
            endpoint(self.data[r].a, self.k.p[r].g.rev(), queries, anchors, &self.ray, &self.p[r])
        };
        let (a, u) = f(0);
        let (b, v) = f(1);
        Masks { a, b, pos: u.into_iter().zip(v).collect() }
    }

    /// Initial relation from node dyads. Does not account for zone/gap
    /// compatibility; angular solver will intersect with that.
    pub fn relation(&self, old: &[I]) -> Relation {
        let mut out = Relation::new(old.len());
        for (packet, anchors) in out.batch.iter_mut().zip(old.chunks(B)) {
            let masks = self.masks(old, anchors);
            for (i, &x) in old.iter().enumerate() {
                // Relation row x, col y, takes comparisons in reverse.
                let [p, e, q] = masks.ask(i, self.ray[x].slot());
                packet[i] = [q, e, p];
            }
        }
        out
    }
}

impl Masks {
    #[inline(always)]
    pub fn ask(&self, query: I, slot: I) -> [Set; 3] {
        let (i, j) = self.pos[query];
        let a = &self.a[i];
        let b = &self.b[j];
        from_fn(|k| {
            let d = (2 * slot + 13 - k) % 12;
            a[d] & b[d]
        })
    }
}
