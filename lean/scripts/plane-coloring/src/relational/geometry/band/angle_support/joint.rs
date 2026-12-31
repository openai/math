//! Joint walk of adjacent rays. One trajectory reads rays in order,
//! in parallel with the other shifted ahead by one (60 degrees).
//! A column fixes an anchor ray. For an arc we require both ray/anchor
//! pairs *and* the adjacent pair itself to be allowed.
//!
//! Used for pinned E jobs only. Tone pairs taken in the raw endpoint
//! frames (avoids context-specific changes of frame at the states).

use super::*;
mod block;
pub use block::Blocker;

pub fn sig(t: [usize; 2], y: Ray, side: bool) -> usize {
    tone(t[0], y.q[0], side) + (tone(t[1], y.q[1], side) << 4)
}

/// Packed base key for the open state on one side of an arc, without
/// its anchor-relative cell. Low bits: raw tone pairs for the two rays.
pub(super) fn base(sig: usize, sig2: usize, cell: usize) -> usize {
    sig + (sig2 << 8) + (cell << 16)
}

struct Group {
    way: Way,
    slot: usize,
    ys: Vec<[usize; 2]>,
}

pub(super) struct Graph {
    /// base key -> state index (before doubling)
    pub ids: HashMap<usize, usize>,
    groups: Vec<Group>,
    slot: Vec<usize>,
}

pub(super) struct Reach {
    pub f: Vec<Set>,
    pub b: Vec<Set>,
}

impl Graph {
    pub fn new(t: [usize; 2], y: &[Ray], rel: &Relation) -> Self {
        // Alphabet way for each ray, for faster grouping.
        let slot: Vec<_> = y.iter().map(|r| r.slot()).collect();
        let signs: Vec<_> = y.iter().map(|&r| [sig(t, r, false), sig(t, r, true)]).collect();
        let ways: Vec<_> =
            y.iter().zip(&signs).map(|(r, s)| (r.d << 16) + s[0] + (s[1] << 8)).collect();

        let mut ids = HashMap::new();
        let mut id = |code: usize| {
            let n = ids.len();
            *ids.entry(code).or_insert(n)
        };

        // Only arcs allowed at the adjacent gap.
        let mut index = HashMap::new();
        let mut groups = vec![];
        for (j, rows) in rel.batch.iter().enumerate() {
            let mut match_slot = [Set::ZERO; 6];
            for (i, &s) in slot[j * B..].iter().take(B).enumerate() {
                match_slot[(s + 5) % 6].add(i);
            }
            for (l, row) in rows.iter().enumerate() {
                let s = slot[l];
                for i in (row[EQ] & match_slot[s]).iter() {
                    let r = j * B + i;
                    let code = ways[l] as u64 + ((ways[r] as u64) << 20);
                    let g = *index.entry(code).or_insert_with(|| {
                        let end = y[l].end();
                        let cell = (s + 5) % 6;
                        let way = Way {
                            a: id(base(signs[l][0], signs[r][0], cell)),
                            b: id(base(signs[l][1], signs[r][1], if end { s } else { cell })),
                            end,
                            vital: false,
                        };
                        groups.push(Group { way, slot: s, ys: vec![] });
                        groups.len() - 1
                    });
                    groups[g].ys.push([l, r]);
                }
            }
        }
        Self { ids, groups, slot }
    }

    pub fn flood(&self, j: usize, rows: &[Block]) -> Reach {
        self.solve(j, rows, false)
    }

    /// With reset, overestimate reachability by "lighting" both
    /// directions at arcs crossing a cell boundary. Losses at this
    /// strength are often cheap: a mandatory cone needn't cross a
    /// cell boundary on the way to its root. Certificates can use
    /// the same rules (and retrograde) as for a full step.
    fn solve(&self, j: usize, rows: &[Block], reset: bool) -> Reach {
        // Doubling as in serial. Low bit: before/after anchor phase.
        // With pin-relative cell this is equivalent to the gap cell
        // relative to the anchor.
        let mut f = vec![Set::ZERO; self.ids.len() * 2];
        let mut b = f.clone();
        let mut eq = [Set::ZERO; 6];
        for (i, &s) in self.slot[j * B..].iter().take(B).enumerate() {
            eq[s].add(i);
        }
        let mut edges = vec![];

        for g in &self.groups {
            let mut allow = Block::default();
            for &[l, r] in &g.ys {
                for k in 0..3 {
                    allow[k] = allow[k] | (rows[l][k] & rows[r][k]);
                }
            }
            let w = g.way;
            for k in 0..3 {
                let (i, m) = (w.src(k), w.dst(k));
                if k == EQ {
                    let seed = allow[k] & eq[g.slot];
                    f[m] = f[m] | seed;
                    b[i] = b[i] | seed;
                    allow[k] = allow[k] ^ seed;
                }
                if i != m && allow[k].any() {
                    if reset && (w.end || k == EQ) {
                        f[m] = f[m] | allow[k];
                        b[i] = b[i] | allow[k];
                    } else {
                        edges.push(Edge { a: i, b: m, w: allow[k] });
                    }
                }
            }
        }
        flood(&mut f, &mut b, &edges);
        Reach { f, b }
    }

    fn cut(&self, reach: &Reach, rows: &mut [Block]) {
        // Require support as left and as right.
        let mut l_ok = vec![Block::default(); rows.len()];
        let mut r_ok = l_ok.clone();
        for g in &self.groups {
            let allow: Block = from_fn(|k| reach.f[g.way.src(k)] & reach.b[g.way.dst(k)]);
            if !allow.iter().any(|s| s.any()) {
                continue;
            }
            for &[l, r] in &g.ys {
                for k in 0..3 {
                    let w = allow[k] & rows[l][k] & rows[r][k];
                    l_ok[l][k] = l_ok[l][k] | w;
                    r_ok[r][k] = r_ok[r][k] | w;
                }
            }
        }
        for (i, row) in rows.iter_mut().enumerate() {
            for k in 0..3 {
                row[k] = l_ok[i][k] & r_ok[i][k];
            }
        }
    }
}

pub(super) fn press(input: Pin, old: &[usize], rel: &mut Relation, reset: bool) {
    debug_assert!(input.n == 2 && input.ends.len() == 2);
    let y = select(input.joint.unwrap(), old);
    let g = Graph::new([input.ends[0].t, input.ends[1].t], &y, rel);
    for (j, rows) in rel.batch.iter_mut().enumerate() {
        g.cut(&g.solve(j, rows, reset), rows);
    }
}

/// Joint reachability asks for an anchored lap: from the destination of an allowed
/// seam arc (zero gap to anchor) to the source of a seam arc (same or
/// different), using arcs off the seam. Equivalently, forward and backward
/// seam reach sets must intersect. `adj` tests adjacent rays; `columns`
/// tests each ray with the anchor (directed row-sym-to-col-anchor format).
/// Return the indices where this test fails.
pub fn joint_reachability(
    t: [usize; 2],
    y: &[Ray],
    adj: &Relation,
    columns: &Relation,
) -> Vec<usize> {
    let g = Graph::new(t, y, adj);
    let mut fails = vec![];
    for (j, rows) in columns.batch.iter().enumerate() {
        let r = g.flood(j, rows);
        let mut ok = Set::ZERO;
        for (&a, &b) in r.f.iter().zip(&r.b) {
            ok = ok | (a & b);
        }
        fails.extend((0..B.min(y.len() - j * B)).filter(|&i| !ok.get(i)).map(|i| j * B + i));
    }
    fails
}

mod grid;
pub use grid::Grid;
