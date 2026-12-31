//! Positive adjacency gates.
//!
//! Index "slots":
//! * zone slot on square/book — values are zone codes
//! * unary pipe slot (book, zone, corner) — values are pipe codes there
//! * binary pipe slot, as unary, but conditioned on a pipe code at a
//!   neighbor.
//!
//! For each slot and value, record earliest requested ban (open stamp).
//! This expiry must be *after* the last supported raw occurrence.
//!
//! Slots to deadline families via hierarchical tables. Each family
//! defines the vector of expiries and a list of requested mask bans.

use super::*;

const INF: I = (1 << RANK_W) - 1;
type Mask = u128;
type Version = (I, Mask); // stamp and mask

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Slot {
    Zone(I),
    Pipe {
        ix: I,                    // pack book:hi/zone/corner:lo
        neighbor: Option<(I, I)>, // axis, neighbor code
    },
}

fn slot(r: &Row) -> Slot {
    let c = r.node.clause;
    if c.pivot == 0 {
        return Slot::Zone(r.b);
    }
    let u = c.pivot - 1;
    let z = c.cube.a[0] as I;
    let neighbor = (0..2).find_map(|j| {
        let x = c.cube.a[1 + (u ^ (j + 1))];
        (x != conflict::ANY).then_some((j, x as I))
    });
    Slot::Pipe { ix: ((r.b << 7 | z) << 2) | u, neighbor }
}

#[derive(Clone, Copy)]
pub struct Gates {
    pub zp: Table,
    unary: Table,
    bank: Table,
    bank_slot: Table,
    expiry: Table,
}

impl Gates {
    /// Family for unary slot (u width 2)
    pub fn one(self, b: Tm, z: Tm, u: Tm) -> Tm {
        self.unary.row(b.app(z).app(u))
    }

    /// Family for binary slot. j width 1 axis
    pub fn two(self, b: Tm, z: Tm, u: Tm, j: Tm, neighbor: Tm) -> Tm {
        let bank = self.bank.row(b.app(z).app(u).app(j));
        self.bank_slot.row(bank.app(neighbor))
    }

    pub fn expiry(self, family: Tm, value: Tm) -> Tm {
        self.expiry.row(family.app(value))
    }
}

/// Version rows and references from DOMAIN leaf rows.
#[derive(Clone, Copy)]
pub struct Versions {
    pub family: Table,
    pub open: Table,
    pub neg: Table, // mask
    pub id: Table,
}

impl Draft {
    pub fn gates(&self, sites: &[Site]) -> (Gates, Versions) {
        let group = self.group(DOMAIN);
        let fetch = |i: I| {
            let r = self.get(group[i]);
            (slot(&r), (sites[r.site].phase.snap.open, r.node.clause.mask))
        };
        let mut slots = BTreeMap::<_, Vec<Version>>::new();
        for i in 0..group.len() {
            let (s, v) = fetch(i);
            slots.entry(s).or_default().push(v);
        }
        let mut families = BTreeMap::new();
        intern(&mut families, vec![]);
        let ids: BTreeMap<_, _> = slots
            .into_iter()
            .map(|(s, mut vs)| {
                unique(&mut vs);
                (s, intern(&mut families, vs))
            })
            .collect();
        let fw = crate::relational_algebra::bits(families.len());
        let mut fs = vec![vec![]; families.len()];
        for (vs, f) in families {
            fs[f] = vs;
        }

        let mut expiry = vec![INF; fs.len() << 7];
        let mut family = vec![];
        let mut open = vec![];
        let mut neg = Column::new(128);
        let mut base = vec![];
        for (f, vs) in fs.iter().enumerate() {
            base.push(family.len());
            for &(time, mask) in vs {
                family.push(f);
                open.push(time);
                neg.push(&Bv::from_fn(128, |i| (mask >> (i * 64)) as u64));
                for x in 0..128 {
                    if mask >> x & 1 != 0 {
                        let e = &mut expiry[(f << 7) + x];
                        *e = (*e).min(time);
                    }
                }
            }
        }
        let versions = Versions {
            family: list(fw, &family),
            open: list(RANK_W, &open),
            neg: Table::intern(neg),
            id: tab(group.len(), crate::relational_algebra::bits(family.len()), |i| {
                let (s, v) = fetch(i);
                let f = ids[&s];
                base[f] + fs[f].binary_search(&v).unwrap()
            }),
        };

        let n = self.batches.len();
        let mut zone = vec![0; n];
        let mut unary = vec![0; n << 9];
        let mut binary = BTreeMap::new();
        for (s, f) in ids {
            match s {
                Slot::Zone(b) => zone[b] = f,
                Slot::Pipe { ix, neighbor: None } => unary[ix] = f,
                Slot::Pipe { ix, neighbor: Some((j, x)) } => {
                    binary.entry(2 * ix + j).or_insert([0; 128])[x] = f;
                }
            }
        }
        let mut banks = BTreeMap::new();
        intern(&mut banks, [0; 128]);
        let mut which = vec![0; n << 10];
        for (i, row) in binary {
            which[i] = intern(&mut banks, row);
        }
        eprintln!(
            "tube slots: {} families {} versions {} banks",
            fs.len(),
            family.len(),
            banks.len()
        );
        let bank = list(crate::relational_algebra::bits(banks.len()), &which);
        let mut bank_slot = vec![[0; 128]; banks.len()];
        for (row, i) in banks {
            bank_slot[i] = row;
        }

        let g = Gates {
            zp: list(fw, &zone),
            unary: list(fw, &unary),
            bank,
            bank_slot: list(fw, bank_slot.as_flattened()),
            expiry: list(RANK_W, &expiry),
        };
        (g, versions)
    }
}
