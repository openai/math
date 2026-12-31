//! No pins. Node context, alphabet = pipes. One parallel column test:
//!
//! 1. Retain beats allowed at their six slots pairwise.
//! 2. Over each anchor (symbol), try walking around the phase circle through
//!    beats compatible at all six slots with the anchor. Backward and forward
//!    reachability trimming.
//! 3. A beat must be seen with hits of compulsory marks (at its slots, or
//!    surviving with a marked anchor).
//! 4. The survivors of 2 are projected to odd pairs; the surviving beats to
//!    even pairs.
//!
//! Rotation quotient: active tracks list IDs in static catalog order.
//! Reachability states are catalog endpoint quiet tunes.

use super::marks::{Oblig, bits128};
use super::*;

struct Active<'a> {
    ways: &'a Ways,
    ids: Vec<u32>,
    recs: Vec<Rec>,
}

fn slots_ok(pair: &Dyads, t: Tune) -> bool {
    for i in 0..6 {
        for j in 0..=i {
            if !pair.get(t[j] as usize, 2 * (i - j), t[i] as usize) {
                return false;
            }
        }
    }
    true
}

impl<'a> Active<'a> {
    fn from(cat: &'a Catalog, node: Node) -> Self {
        let ways = cat.ways(node.t);
        let mut ids = Vec::with_capacity(node.tunes.len());
        let mut recs = Vec::with_capacity(node.tunes.len());
        for &id in node.tunes {
            let rec = &ways.recs[id as usize];
            if slots_ok(node.pair, rec.tune) {
                ids.push(id);
                recs.push(*rec);
            }
        }
        Self { ways, ids, recs }
    }
}

type Masks = [Set; 6];

#[inline(always)]
fn tune_mask(buf: &[Masks], t: Tune) -> Masks {
    from_fn(|j| {
        let mut m = Set::ONE;
        for k in 0..6 {
            m = m & buf[t[k] as usize][(k + 6 - j) % 6];
        }
        m
    })
}

/// Input support and reachability for one batch of anchor symbols.
struct Batch {
    col: Vec<usize>, // pipe → batch index (B absent)
    support: Vec<Masks>,
    f: Vec<Set>,
    b: Vec<Set>,
}

impl Batch {
    fn solve(pair: &Dyads, acts: &Active, cols: &[usize]) -> Self {
        let ways = acts.ways;
        let mut col = vec![B; pair.ord.len()];
        let mut support = vec![[Set::ZERO; 6]; col.len()];
        for (k, &x) in cols.iter().enumerate() {
            col[x] = k;
            for &p in &pair.ps {
                for g in bits((pair.gaps(x, p) & 0xaaa) as u64) {
                    support[p][g / 2].add(k);
                }
            }
        }
        let mut f = vec![Set::ZERO; ways.states.len()];
        let mut b = f.clone();
        let mut edges = vec![];
        for chunk in acts.recs.chunk_by(|x, y| x.st == y.st) {
            let [l, r] = chunk[0].st;
            let left = ways.rot[l as usize];
            let right = ways.rot[r as usize];
            let mut total = [Set::ZERO; 6];
            for rec in chunk {
                // Seed arc: at the anchor itself. Backward base is the key
                // just before the *rotated* arc (+1).
                for i in 0..6 {
                    let k = col[rec.tune[i] as usize];
                    if k < B {
                        f[right[i] as usize].add(k);
                        b[left[(i + 1) % 6] as usize].add(k);
                    }
                }
                if l != r {
                    let mm = tune_mask(&support, rec.tune);
                    for i in 0..6 {
                        total[i] = total[i] | mm[i];
                    }
                }
            }

            for i in 0..6 {
                if total[i].any() {
                    edges.push(Edge { a: left[i] as usize, b: right[i] as usize, w: total[i] });
                }
            }
        }
        flood(&mut f, &mut b, &edges);
        Self { col, support, f, b }
    }

    fn fail_seed(&self, ways: &Ways, rec: &Rec) -> bool {
        let [l, r] = rec.st;
        for i in 0..6 {
            let k = self.col[rec.tune[i] as usize];
            if k < B {
                let s = ways.rot[l as usize][(i + 1) % 6] as usize;
                let d = ways.rot[r as usize][i] as usize;
                if !self.f[s].get(k) || !self.b[d].get(k) {
                    return true;
                }
            }
        }
        false
    }
}

/// No-pin node sweep. Input Dyads must be clean and symmetric.
/// Returns clean symmetric relation and a subset of the tunes.
pub fn node(cat: &Catalog, node: Node) -> (Dyads, Vec<u32>) {
    run(cat, node, None)
}

#[derive(Default)]
pub(super) struct Trace {
    /// Outputs before final meet/clean. Dyads orientation y→x means
    /// anchor x supported.
    pub raw: Option<Dyads>,
    pub before_clean: Option<Dyads>,
    /// Beats passing slot + seed, but still needing marks.
    pub unmet: HashMap<u32, u128>,
}

pub(super) fn run(cat: &Catalog, node: Node, mut trace: Option<&mut Trace>) -> (Dyads, Vec<u32>) {
    let pair = node.pair;
    let acts = Active::from(cat, node);
    if acts.recs.is_empty() && trace.is_none() {
        return (Dyads::new(node.t, &Mask::default()), vec![]);
    }

    let obl = Oblig::node(cat, node);
    let batches: Vec<_> = pair.ps.chunks(B).map(|cols| Batch::solve(pair, &acts, cols)).collect();
    let base: Vec<_> =
        acts.recs.iter().map(|rec| !batches.iter().any(|b| b.fail_seed(acts.ways, rec))).collect();
    let mut need: Vec<_> = acts
        .recs
        .iter()
        .map(|rec| {
            let m = rec.tune.iter().fold(0, |m, &p| m | obl.hit[p as usize]);
            obl.need & (!m | obl.odd)
        })
        .collect();

    let mut out = pair.blank();

    for (cols, b) in pair.ps.chunks(B).zip(&batches) {
        let mut hit = [Set::ZERO; 128];
        for (k, &x) in cols.iter().enumerate() {
            bits128(obl.hit[x], |m| hit[m].add(k));
        }
        let mut accepted = vec![[Set::ZERO; 6]; b.col.len()];
        for (i, rec) in acts.recs.iter().enumerate() {
            if !base[i] {
                continue;
            }
            let [l, r] = rec.st;
            let mut m = tune_mask(&b.support, rec.tune);
            let mut some = Set::ZERO;
            for j in 0..6 {
                m[j] = m[j]
                    & b.f[acts.ways.rot[l as usize][j] as usize]
                    & b.b[acts.ways.rot[r as usize][j] as usize];
                some = some | m[j];
            }
            if !some.any() {
                continue;
            }

            bits128(need[i], |bit| {
                if (hit[bit] & some).any() {
                    need[i] ^= 1u128 << bit;
                }
            });

            for j in 0..6 {
                let row = &mut accepted[rec.tune[j] as usize];
                for k in 0..6 {
                    row[k] = row[k] | m[(j + 6 - k) % 6];
                }
            }
        }
        for &p in &pair.ps {
            // Record reversed index for locality. Meet below makes symmetric.
            for k in 0..6 {
                for i in accepted[p][k].iter() {
                    out.add(p, 11 - 2 * k, cols[i]);
                }
            }
        }
    }

    let mut live = Vec::new();
    for (i, rec) in acts.recs.iter().enumerate() {
        if !base[i] || need[i] != 0 {
            continue;
        }
        live.push(acts.ids[i]);
        for j in 0..6 {
            for k in 0..6 {
                out.add(rec.tune[j] as usize, 2 * k, rec.tune[(j + k) % 6] as usize);
            }
        }
    }

    if let Some(t) = &mut trace {
        t.raw = Some(out.clone());
        for (i, &id) in acts.ids.iter().enumerate() {
            if base[i] && need[i] != 0 {
                t.unmet.insert(id, need[i]);
            }
        }
    }
    for &p in &out.ps {
        for &q in &out.ps {
            let mask = out.gaps(p, q);
            let j = out.at(q, p);
            out.mat[j] &= (mask & 1) | ((mask & !1).reverse_bits() >> 3);
        }
    }
    if let Some(t) = trace {
        t.before_clean = Some(out.clone());
    }
    out.clean(node.t);
    (out, live)
}
