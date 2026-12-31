//! Gather the Joint reachability columns for one row: root relation intersect
//! endpoint dyad constraints. Two speedups for running many jobs on
//! the same lane:
//! * Pre-merge the free endpoint in half-jobs.
//! * Store the resulting relation in vertical stripes of 64 columns;
//!   row bit patterns often repeat. When we have to squeeze away
//!   arbitrary unused columns we can operate once on each pattern.

use super::*;

type Word = [u64; 3];

struct Stripe {
    id: Vec<u16>,
    dict: Vec<Word>,
}

struct Table {
    stripes: Vec<Stripe>,
}
impl Table {
    fn new(r: &Relation) -> Self {
        let stripes = (0..r.n.div_ceil(64))
            .map(|j| {
                let rows = &r.batch[j * 64 / B];
                let mut dict = vec![];
                let mut map = HashMap::new();
                let id = rows
                    .iter()
                    .map(|row| {
                        let word = from_fn(|k| row[k].0[j % (B / 64)]);
                        *map.entry(word).or_insert_with(|| {
                            dict.push(word);
                            short(dict.len() - 1)
                        })
                    })
                    .collect();
                Stripe { id, dict }
            })
            .collect();
        Self { stripes }
    }

    fn restrict(&self, ix: &[I]) -> Relation {
        let mut rel = Relation::new(ix.len());
        let mut dict = vec![];
        for (rows, ys) in rel.batch.iter_mut().zip(ix.chunks(B)) {
            for (col, zs) in ys.chunks(64).enumerate() {
                let mut offset = 0;
                for kept in zs.chunk_by(|a, b| a / 64 == b / 64) {
                    let stripe = &self.stripes[kept[0] / 64];
                    shift(&stripe.dict, &mut dict, kept, offset);
                    offset += kept.len();
                    for (row, &x) in rows.iter_mut().zip(ix) {
                        let word = &dict[stripe.id[x] as I];
                        for k in 0..3 {
                            row[k].0[col] |= word[k];
                        }
                    }
                }
            }
        }
        rel
    }
}

/// Squeeze bits into an interval via binary shifts. Suppose kept bit
/// j must move down by d to reach its squeezed index. Move by low bits
/// of d first: after each stage positions remain strictly increasing
/// (squeezed index plus d rounded down).
fn shift(src: &[Word], dst: &mut Vec<Word>, kept: &[I], offset: I) {
    let mut mask = 0;
    let mut moves = [0; 6];
    for (i, &j) in kept.iter().enumerate() {
        let x = j % 64;
        mask |= 1 << x;
        let d = x - i;
        for k in bits(d as u64) {
            moves[k] |= 1 << (i + ((d >> k) << k));
        }
    }
    dst.resize(src.len(), [0; 3]);
    for (word, out) in src.iter().zip(dst) {
        for k in 0..3 {
            let mut x = word[k] & mask;
            for i in 0..6 {
                x = (x & !moves[i]) | ((x & moves[i]) >> (1 << i));
            }
            out[k] = x << offset;
        }
    }
}

fn endpoint(rel: &mut Relation, rays: &[Ray], p: &[I], d: &Dyads, rev: bool) {
    let xs: Vec<_> = (0..rel.n).collect();
    for (packet, ys) in rel.batch.iter_mut().zip(xs.chunks(B)) {
        let (blocks, index) = rows::endpoint(d, rev, &xs, ys, rays, p);
        for (x, row) in packet.iter_mut().enumerate() {
            let block = &blocks[index[x]];
            for k in 0..3 {
                row[k] = row[k] & block[(2 * rays[x].slot() + 11 + k) % 12];
            }
        }
    }
}

#[derive(Default)]
pub(super) struct Cache([OnceLock<Table>; 3]);

impl Cache {
    pub(super) fn columns(&self, w: &Work, i: &Input) -> Relation {
        let free = w.half.map(|r| 1 - r);
        let table = self.0[free.unwrap_or(2)].get_or_init(|| {
            let rel = w.rel.unwrap();
            if let Some(r) = free {
                // Free endpoint: same root context and identity frame.
                let mut rel = rel.clone();
                let p: Vec<_> = w.rays.iter().map(|y| y.q[r]).collect();
                endpoint(&mut rel, w.rays, &p, i.data[r].a, false);
                Table::new(&rel)
            } else {
                Table::new(rel)
            }
        });
        let mut rel = table.restrict(&i.ix);
        for r in 0..2 {
            if Some(r) != free {
                endpoint(&mut rel, &i.ray, &i.p[r], i.data[r].a, w.k.p[r].g.rev());
            }
        }
        rel
    }
}
