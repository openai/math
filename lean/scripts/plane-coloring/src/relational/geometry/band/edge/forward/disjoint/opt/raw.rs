//! Find usable obstacles. Here we simply invert the exact memo-to-ledger
//! projections. Each hit corresponds to a ledger obstacle available strictly
//! before this stamp, with the right canonical slot, so in particular the
//! referenced memo is available at this stamp. No inheritance needed:
//! obstacle intervals already account for whole canonical subtrees.
//!
//! We expect these simple obstacles alone to suffice. E.g. node losses
//! inherited in solver exist as exact obstacles at the loss contexts in
//! canonical frames because pair tables are symmetrized before splits.
//! Static incompatibilities not needed because we only examine rays of
//! this lane, viable in those tables.

use super::*;

struct Loss {
    birth: I, // epoch
    has: u32,
    sym: Vec<(u16, u32)>,
    pair: HashMap<u16, Vec<(u16, u8, u32)>>,
}

pub(super) struct Obstacles {
    nodes: Vec<Loss>,
    no_port: HashMap<(Side, Clip), u32>,
    sym: Vec<[Vec<(Clip, u32)>; 2]>, // indexed by global ray
    lane: Vec<I>,
}

fn read_rows(pack: &Pack, name: &str, mut row: impl FnMut(u128, u32)) {
    if let Some((keys, ranks)) = pack.ledger_tables(name) {
        let (a, b) = (keys.data(), ranks.data());
        assert!(a.w() <= 128);
        for j in 0..a.len() {
            let hi = if a.w() <= 64 { 0 } else { a.word(j, 1) };
            row((a.word(j, 0) as u128) | ((hi as u128) << 64), b.word(j, 0) as u32);
        }
    }
}

impl Obstacles {
    pub(super) fn spine(&self, x: I) -> I {
        self.lane[x]
    }

    pub(super) fn new(ports: &Ports, pack: &Pack, file: &NodeData) -> Self {
        let mut nodes: Vec<_> = file
            .entries
            .iter()
            .map(|e| Loss { birth: e.birth, has: u32::MAX, sym: vec![], pair: HashMap::new() })
            .collect();
        read_rows(pack, "N.Has", |k, s| {
            let h = &mut nodes[k as I].has;
            *h = s.min(*h);
        });

        let ctx = |k: u128| k as I & ((1 << 24) - 1);
        read_rows(pack, "N.Sym", |k, s| {
            nodes[ctx(k)].sym.push(((k >> 24) as u16, s));
        });
        read_rows(pack, "N.Pair", |k, s| {
            let pairs = &mut nodes[ctx(k)].pair;
            let p = (k >> 24) as u16 & 1023;
            let d = (k >> 34) as u8 & 15;
            let q = (k >> 38) as u16;
            pairs.entry(p).or_default().push((q, d, s));
            pairs.entry(q).or_default().push((p, neg(d as I) as u8, s));
        });
        let mut lane = vec![];
        for (sp, ys) in source().rays().iter().enumerate() {
            lane.resize(lane.len() + ys.len(), sp);
        }
        let mut sym = vec![[vec![], vec![]]; lane.len()];
        let mut no_port = HashMap::new();
        for (name, ray) in [(HAS, false), (SYM, true)] {
            read_rows(pack, name, |k, s| {
                if k >> ENDS & 3 != 0 {
                    return;
                }
                let l = L::unpack(k);
                for r in 0..2 {
                    if l.p[1 - r].i >= 4 {
                        continue;
                    }
                    let id = small(ports.slot(l.p[r]));
                    if ray {
                        let x = (k >> CODE) as I;
                        assert_eq!(lane[x], l.sp);
                        sym[x][r].push((id, s));
                    } else {
                        let k = ((2 * l.sp + r) as Side, id);
                        let h = no_port.entry(k).or_insert(u32::MAX);
                        *h = s.min(*h);
                    }
                }
            });
        }
        Self { nodes, no_port, sym, lane }
    }

    pub(super) fn events(
        &self,
        ports: &Ports,
        e: End,
        t: u32,
        epoch: I,
    ) -> impl Fn(Sel) -> Vec<Clip> + '_ {
        let mut all = vec![];
        // Bucket 12 for any gap.
        let bucket = |q: I, d: I| q * 13 + d;
        let mut label = vec![vec![]; 1024 * 13];

        let ty = ty(e.ty);
        let mut todo = vec![ports.roots[e.ty]];
        while let Some(j) = todo.pop() {
            let x = &ports.slots[j];
            let p = x.p;
            let loss = &self.nodes[p.i];
            if loss.birth > epoch {
                continue;
            }
            let id = small(j);
            let pivot = ty.perm[p.g.0][e.pivot] as u16;
            if loss.has < t
                || loss.sym.iter().any(|&(q, s)| q == pivot && s < t)
                || self.no_port.get(&(e.side, id)).is_some_and(|&s| s < t)
            {
                all.push(id);
                continue;
            }
            let g = p.g.inv();
            let q0 = |q: u16| ty.perm[g.0][q as I];
            for &(q, s) in &loss.sym {
                if s < t {
                    label[bucket(q0(q), 12)].push(id);
                }
            }
            if let Some(row) = loss.pair.get(&pivot) {
                for &(q, d, s) in row {
                    if s < t {
                        label[bucket(q0(q), g.gap(d as I))].push(id);
                    }
                }
            }
            todo.extend(x.children.clone().rev());
        }

        move |sel| match sel {
            Sel::Any => all.clone(),
            Sel::Label(q, d) => {
                let mut v = label[bucket(q as I, 12)].clone();
                v.extend_from_slice(&label[bucket(q as I, d as I)]);
                v
            }
            Sel::Ray(x) => {
                self.sym[x as I][e.r].iter().filter_map(|&(c, s)| (s < t).then_some(c)).collect()
            }
        }
    }
}
