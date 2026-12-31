//! Whitelists for the compact pack.

use super::*;
use std::collections::{BTreeMap, BTreeSet, HashMap};

pub(super) fn register(
    pack: &mut Pack,
    a: Adapter,
    d: Option<deficits::Deficit>,
    guide: Option<Guide>,
    tasks: Vec<Task>,
) -> [Service; 3] {
    struct Group {
        key: Bv,
        base: Stamp,
        inputs: Column,
        sels: [BTreeSet<Bv>; 3],
    }
    // For nodes, merge tasks by type; all tasks of a given type
    // have the same inputs and selector interpretations.
    let ty = a.node.then(|| Program::new(&[Tm::var(a.kw, 0)], &[a.ty()]));
    let gw = if a.node { a.ty().w() } else { 32 };
    let mut gs = BTreeMap::new();
    for Task { job, key, base, inputs, sels } in tasks {
        if sels.is_empty() {
            continue;
        }
        assert_eq!(inputs.w(), a.xw);
        let id = if let Some(t) = &ty {
            t.scalar(std::slice::from_ref(&key)).pop().unwrap()
        } else {
            Bv::new(gw, job as usize)
        };
        let g =
            gs.entry(id).or_insert_with(|| Group { key, base, inputs, sels: Default::default() });
        for s in sels {
            g.sels[s.kind() as usize].insert(s.pack());
        }
    }

    let mut eval = a.evaluators().into_iter();
    Kind::ALL.map(|kind| {
        let eval = eval.next().unwrap();
        let sw = a.sw(kind);
        let mut addrs = Column::new(gw + sw);
        let mut ctxs = Column::new(a.kw);
        let mut bases = Column::new(pack.rank_w());
        let mut groups = vec![];
        let mut payload = Allow::default();
        for (group, g) in gs.iter_mut() {
            let sels: Vec<_> = std::mem::take(&mut g.sels[kind as usize]).into_iter().collect();
            if sels.is_empty() {
                continue;
            }
            for sel in &sels {
                groups.push(ctxs.len());
                addrs.push(&group.app(sel));
            }
            ctxs.push(&g.key);
            bases.push(&Bv::new(pack.rank_w(), g.base));
            let mut allowed = vec![vec![]; sels.len()];
            eval.run(&g.key, &sels, &g.inputs, |i, j| {
                allowed[i].push(g.inputs.get(j));
            });
            for xs in allowed {
                payload.record(xs);
            }
        }

        let addrs = Table::intern(addrs);
        let (list, whitelist) = payload.tables(a.xw);
        let name = format!("{}.Boundary.{kind:?}", a.prefix);

        // Token: ordinal in the task table and selector (checked against the table).
        let ix = Tm::var(addrs.bits() + sw, 1);
        let sel = ix.resize(sw);
        let ord = ix.extract(sw, addrs.bits());
        let (k, x) = a.split(pack.schema().key(a.sym));

        let (rank, scope) = if a.node {
            // Shared by node type.
            (Tm::zero(pack.rank_w()), a.ty().at(k).eqb(addrs.row(ord).extract(sw, gw)))
        } else {
            let group = ids(ctxs.len(), groups).row(ord);
            (Table::intern(bases).row(group), k.eqb(Table::intern(ctxs).row(group)))
        };
        let entry = list.row(ord).app(x);
        let claim = Claim {
            pred: a.sym.into(),
            ix_w: ix.w(),
            rank,
            priority: 100,
            valid: ord.below(addrs.n()).and(sel.eqb(addrs.row(ord).resize(sw))),
            guard: scope,
            effect: a.matches(kind, k, x, sel).not().or(whitelist.has(entry)),
        };
        pack.add(&name, claim, move |s| {
            s.project(s.root(), a.projection);
            // After scanning selectors, join to static rays via the guide.
            s.scan(ord);
            if let Some(g) = guide {
                let root = s.root();
                match kind {
                    Kind::Side => g.side(s, root, sel.resize(1)),
                    Kind::Note => g.note(s, root, sel.resize(2)),
                    Kind::Mark => g.mark(s, root, sel.resize(sw - 1)),
                }
            }
            s.scan(x);
            if let Some(d) = d {
                let root = s.root();
                d.cite(s, root, a);
            }
        });
        Service { name, addrs, scan: whitelist.rank(entry) }
    })
}

#[derive(Clone)]
pub(super) struct Service {
    name: String,
    addrs: Table,
    scan: Tm,
}

impl Service {
    pub(super) fn cite(&self, s: &mut Session, a: Adapter, atom: Atom, job: Tm, sel: Sel<Tm>) {
        let (k, _) = a.split(atom.key());
        let sel = sel.pack();
        let group = if a.node { a.ty().at(k) } else { job };
        let ix = self.addrs.rank(group.app(sel)).app(sel);
        let r = s.cite(atom, &self.name, ix);
        s.activate(r);
        s.scan(crate::band_claims::sub(&[atom.key(), ix])(self.scan));
    }
}

// Deduplicate lists; preserve deterministic order of insertion.
#[derive(Default)]
struct Allow {
    id: HashMap<Vec<Bv>, usize>,
    ord: Vec<usize>,
}

impl Allow {
    fn record(&mut self, mut xs: Vec<Bv>) {
        xs.sort_unstable();
        xs.dedup();
        let n = self.id.len();
        self.ord.push(*self.id.entry(xs).or_insert(n));
    }

    fn tables(self, xw: usize) -> (Table, Table) {
        let n = self.id.len();
        let mut sets = vec![vec![]; n];
        for (xs, i) in self.id {
            sets[i] = xs;
        }
        let t = ids(n, self.ord);
        let mut pairs = Column::new(t.w() + xw);
        for (i, xs) in sets.into_iter().enumerate() {
            let label = Bv::new(t.w(), i);
            for x in xs {
                pairs.push(&label.app(&x));
            }
        }
        (t, Table::intern(pairs))
    }
}

fn ids(n: usize, data: Vec<usize>) -> Table {
    let w = crate::relational_algebra::bits(n.saturating_sub(1));
    Table::intern(Column::from_fn(w, data.len(), |j| Bv::new(w, data[j])))
}
