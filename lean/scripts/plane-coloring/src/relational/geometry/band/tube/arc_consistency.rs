//! Single-anchor arc consistency on shots.
//!
//! Anchor a shot x. Other shots y must agree with x at their relative gap
//! (all corner dyads).
//!
//! * Therefore, zone and marker witnesses must be possible even with
//!   these restrictions.
//! * There must be an exit transition in either direction:
//!   the signature (open cell ID plus four letters) on that side
//!   matched on the other side of some shot not a loop. For this
//!   we do not check pair compatibility.
//!
//! Repeat until stable (or beam failure or round cap). Not tracking
//! compatibility between different witnesses.

use super::*;

pub type Key = u64;
type Row<'a> = [&'a [u16]; 4];

/// Low 24 bits = four letters; from bit 24 store current open-cell id
pub fn signature(w: &Shots, x: &Shot, side: I) -> Key {
    let z = zone(x.z as I);
    let cell = if side == 0 { z.start() } else { z.next(w.sq.layers()) };
    let mut k = (cell.index() as u64) << 24;
    for u in 0..4 {
        let t = w.sq.corner(u).t;
        let q = pipe(t, x.p[u] as I);
        let l = [q.l, q.r][side];

        k |= (l as u64) << (u * 6);
    }
    k
}

struct Mini {
    z: u8,
    p: [u16; 4], // dyad ordinal
}

struct Tab {
    n: I,
    mat: Vec<u16>,
}

struct Local {
    ix: Vec<I>, // initial mask shots
    xs: Vec<Mini>,
    key: Vec<[Key; 2]>,
    tab: [Tab; 4],
    targets: Vec<(Need, Vec<I>)>, // local indices
}

pub fn flip() -> &'static [u16] {
    static F: OnceLock<Vec<u16>> = OnceLock::new();
    F.get_or_init(|| (0..4096).map(|w| bits(w).map(|i| 1 << neg(i)).sum()).collect())
}

pub fn mark_gap(x: Zone, y: Zone) -> u16 {
    x.orders(y).map(|k| 1 << gap(x.slot, y.slot, k)).sum()
}

/// witness chosen phase-aligned for same layer
pub fn cell_gap(x: Zone, y: Zone) -> I {
    x.gap(y)
}

type Gaps = [[[u16; 24]; 24]; 2];
pub fn gaps() -> &'static Gaps {
    static GAPS: OnceLock<Gaps> = OnceLock::new();
    GAPS.get_or_init(|| {
        [
            from_fn(|i| from_fn(|j| mark_gap(zone(i), zone(j)))),
            from_fn(|i| from_fn(|j| 1 << cell_gap(zone(i), zone(j)))),
        ]
    })
}

impl Local {
    fn new(g: &Grid, b: Beam, m: &Bits) -> Self {
        let nz = g.w.sq.layers() * 6;
        let ix: Vec<_> = m.iter().collect();
        let mut targets = vec_n(nz, |z| (Need::Cell(z), vec![]));
        let mut xs = Vec::with_capacity(ix.len());
        let mut key = Vec::with_capacity(ix.len());

        for (i, &x) in ix.iter().enumerate() {
            let q = &g.w.xs[x];
            targets[q.z as I].1.push(i);
            xs.push(Mini { z: q.z, p: [0; 4] });
            key.push(from_fn(|r| signature(&g.w, q, r)));
        }

        let tab = from_fn(|u| {
            let p = g.d.dom[u][b[u]];
            let v = &g.s.vertices[&p.i];
            let dy = v.dyad.as_ref().unwrap();
            let f = &ty(v.t).perm[p.g.0];

            let off = targets.len();
            targets.extend((0..v.marks.len()).map(|j| (Need::Mark(u, j), vec![])));
            for (i, &x) in ix.iter().enumerate() {
                let q = f[g.w.xs[x].p[u] as I];
                xs[i].p[u] = short(dy.ord[q]);
                for j in bits(v.dot[q] as u64) {
                    targets[off + j].1.push(i);
                }
            }

            let mut mat = dy.mat.clone();
            if p.g.rev() {
                let f = flip();
                for z in &mut mat {
                    *z = f[*z as I];
                }
            }
            Tab { n: dy.ps.len() + 1, mat }
        });
        Self { ix, xs, key, tab, targets }
    }

    #[inline(always)]
    fn row(&self, i: I) -> Row<'_> {
        from_fn(|u| &self.tab[u].mat[self.tab[u].n * self.xs[i].p[u] as I..])
    }

    #[inline(always)]
    fn fits(&self, row: Row, j: I, ds: u16) -> bool {
        (0..4).fold(ds, |s, u| s & row[u][self.xs[j].p[u] as I]) != 0
    }

    fn test_exit(&self, side: I, live: &mut Vec<I>, mut lost: impl FnMut(I, Key)) {
        let has: std::collections::HashSet<_> = live
            .iter()
            .map(|&j| self.key[j])
            .filter(|[a, b]| a != b)
            .map(|k| k[1 - side])
            .collect();
        live.retain(|&i| {
            let k = self.key[i][side];
            if has.contains(&k) {
                return true;
            }
            lost(self.ix[i], k);
            false
        });
    }

    fn test_needs(&self, live: &mut Vec<I>, mut lost: impl FnMut(I, Need)) {
        let mut ok = vec![false; self.ix.len()];
        for &i in live.iter() {
            ok[i] = true;
        }
        let mut targets = self.targets.clone();
        for (_, v) in &mut targets {
            v.retain(|&j| ok[j]);
        }
        targets.sort_by_key(|(_, v)| v.len());

        let gaps = gaps();
        live.retain(|&i| {
            let row = self.row(i);
            'need: for (t, v) in &mut targets {
                let g = &gaps[matches!(t, Need::Cell(_)) as I][self.xs[i].z as I];
                for (k, &j) in v.iter().enumerate() {
                    if self.fits(row, j, g[self.xs[j].z as I]) {
                        v.swap(0, k);
                        continue 'need;
                    }
                }
                lost(self.ix[i], *t);
                return false;
            }
            true
        });
    }
}

#[derive(Clone, Copy)]
pub enum Loss {
    Exit(I, Key),
    Need(Need),
}

/// Starting beam mask must already pass coverage.
/// Replace m by surviving shots; if the beam fails returns Some.
pub fn prune(
    mode: u8,
    g: &Grid,
    b: Beam,
    m: &mut Bits,
    mut log: impl FnMut(I, I, Loss),
) -> Option<Need> {
    let l = Local::new(g, b, m);
    let mut live: Vec<I> = (0..l.ix.len()).collect();
    let mut stable = 0;
    assert!(mode >= 2);
    for pass in 0..(if mode == 2 { 1 } else { AC_LIMIT }) {
        let len = live.len();
        match (pass + 2) % 3 {
            2 => l.test_needs(&mut live, |i, t| {
                m.del(i);
                log(pass, i, Loss::Need(t));
            }),
            p => l.test_exit(1 - p, &mut live, |i, k| {
                m.del(i);
                log(pass, i, Loss::Exit(1 - p, k));
            }),
        }
        if live.len() == len {
            stable += 1;
            if stable == 3 {
                break;
            }
        } else {
            let fail = g.fail(b, m);
            if fail.is_some() {
                return fail;
            }
            stable = 0;
        }
    }
    None
}
