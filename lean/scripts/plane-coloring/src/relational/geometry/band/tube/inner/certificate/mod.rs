//! Compact certification of Tube misses.

use super::*;
use conflict::{Item, Step};
use refute::{Booklet, Leaf, Ticket};

pub(super) struct Input<'a> {
    sites: Vec<Site<'a>>,
    asks: Column,
    pub table: Table,
    pub ids: Table,
    rows: Vec<(I, Query)>,
}

impl<'a> Input<'a> {
    pub fn new(f: &'a TubeData, prev: &crate::band_claims::Demand) -> Self {
        let sites = f.jobs();
        let asks = prev.sorted(BAN, WIDTH);
        // Compact lookup, earliest requested site per key
        let mut rows: Vec<_> = asks
            .iter()
            .map(|x| {
                let (id, q) = Query::decode(x);
                (q.key(sites[id]), id, q)
            })
            .collect();
        rows.sort_unstable();
        rows.dedup_by(|x, y| x.0 == y.0);
        let table = Table::lit(Column::from_fn(W, rows.len(), |i| rows[i].0.clone()));
        let ids = Table::lit(Column::from_fn(JOB, rows.len(), |i| bv(JOB, rows[i].1)));
        let rows = rows.into_iter().map(|(_, i, q)| (i, q)).collect();
        Self { sites, asks, table, ids, rows }
    }

    fn compile(&self) -> Draft {
        Draft::new(refute::all(&self.sites, &self.asks, &self.rows))
    }
}

type Node = Item<Leaf>;
type Name = &'static str;

const DOMAIN: Name = "T.N/domain";
const TEST: Name = "T.N/test";
const GAP: Name = "T.N/gap";
const BAR_NEG: Name = "T.N/bar";
const PAIR_NEG: Name = "T.N/pair";
const NEED: Name = "T.N/need";
const EXIT: Name = "T.N/exit";

fn group(node: &Node) -> Option<Name> {
    let Step::Leaf(l) = &node.step else {
        return None;
    };
    Some(match l {
        Leaf::Domain => DOMAIN,
        Leaf::Ticket => TEST,
        Leaf::Gap => GAP,
        Leaf::Bridge { .. } => BAR_NEG,
        Leaf::Pair => PAIR_NEG,
        Leaf::Need { .. } => NEED,
        Leaf::Exit(_) => EXIT,
    })
}

struct Batch {
    book: Booklet,
    /// global node IDs
    ids: Vec<u32>,
    fuel: Vec<u32>,
}

#[derive(Clone, Copy)]
struct Ref {
    batch: u32,
    local: u32,
}

struct Draft {
    batches: Vec<Batch>,
    /// None: binary resolution group
    groups: BTreeMap<Option<Name>, Vec<Ref>>,
    n: I,
}

impl Draft {
    fn new(books: Vec<Booklet>) -> Self {
        let mut batches = vec![];
        let mut groups = BTreeMap::new();
        for book in books {
            let batch = small(batches.len());
            let ids = vec![!0; book.proof.len()];
            let mut fuel: Vec<u32> = Vec::with_capacity(ids.len());
            for (i, node) in book.proof.iter().enumerate() {
                groups
                    .entry(group(node))
                    .or_insert_with(Vec::new)
                    .push(Ref { batch, local: small(i) });
                let k = match &node.step {
                    Step::Merge(l, r) => fuel[*l as I].max(fuel[*r as I]) + 1,
                    Step::Leaf(Leaf::Need { proof, .. }) => fuel[*proof as I] + 2,
                    Step::Leaf(Leaf::Exit(e)) => {
                        e.proof.iter().map(|&i| fuel[i as I]).max().unwrap() + 2
                    }
                    _ => 1,
                };
                fuel.push(k);
            }
            batches.push(Batch { book, ids, fuel });
        }

        let mut n = 0;
        for r in groups.values().flatten() {
            batches[r.batch as I].ids[r.local as I] = small(n);
            n += 1;
        }
        Self { batches, groups, n }
    }

    fn encode(&self, sites: &[Site]) -> resolution::Encoder {
        let mut enc = resolution::Encoder::new(self.n);
        for (&name, rr) in &self.groups {
            if let Some(name) = name {
                enc.leaf_group(name);
            }
            for r in rr {
                let b = &self.batches[r.batch as I];
                let n = r.local as I;
                assert_eq!(enc.len(), b.ids[n] as I);
                let node = &b.book.proof[n];
                let c = node.clause;
                let fields = from_fn(|i| {
                    if i == resolution::SQ { small(b.book.cat.square) } else { c.cube.field(i) }
                });
                let rank = sites[b.book.stages[node.stage].site].phase.pre - 80;
                match node.step {
                    Step::Leaf(_) => enc.leaf(rank, b.fuel[n], fields, c.pivot as u8, c.mask),
                    Step::Merge(l, r) => enc.binary(
                        rank,
                        b.fuel[n],
                        fields,
                        c.pivot as u8,
                        c.mask,
                        [b.ids[l as I], b.ids[r as I]],
                    ),
                }
            }
        }
        enc
    }
}

fn tab(n: I, w: I, mut f: impl FnMut(I) -> I) -> Table {
    Table::intern(Column::from_fn(w, n, |i| bv(w, f(i))))
}

fn list(w: I, xs: &[I]) -> Table {
    tab(xs.len(), w, |i| xs[i])
}

mod fields;
use fields::*;

struct Row<'a> {
    b: I,
    batch: &'a Batch,
    node: &'a Node,
    site: I,
}

impl Draft {
    fn group(&self, name: Name) -> &[Ref] {
        self.groups.get(&Some(name)).map_or(&[], Vec::as_slice)
    }
    fn get(&self, r: Ref) -> Row<'_> {
        let b = r.batch as I;
        let batch = &self.batches[b];
        let node = &batch.book.proof[r.local as I];
        Row { b, batch, node, site: batch.book.stages[node.stage].site }
    }
}

mod gates;

use crate::band_claims::Builder;
use crate::joins::frame::Frame;
use crate::relational_algebra::{Proof, Thm, bits};
use gates::*;

mod script;
use script::*;
mod positive;

use crate::relational_rules::Instance;
use positive::Positive;
use resolution::{Cert, Data};

#[derive(Clone, Copy)]
struct Tools<'a> {
    pos: Positive,
    reg: &'a Instance,
}

impl Tools<'_> {
    fn labels(self) -> Labels {
        self.pos.l
    }
    fn keys(self) -> Keys {
        self.pos.keys
    }
    fn field(self, name: &str, args: &[Tm]) -> Tm {
        self.reg.scalars[name].at(args)
    }
}

/// Shorter-lived data for generating the proof components.
#[derive(Clone, Copy)]
struct Factory<'f, 'a> {
    tools: Tools<'a>,

    draft: &'f Draft,
    input: &'f Input<'a>,
    cert: &'f Cert,
    versions: Versions,
}

/// Nonempty group of leaf nodes.
#[derive(Clone, Copy)]
struct Group<'f, 'a> {
    f: Factory<'f, 'a>,
    name: Name,
}

impl<'f, 'a> Group<'f, 'a> {
    fn len(self) -> I {
        self.f.draft.group(self.name).len()
    }

    fn site(self, i: I) -> Site<'a> {
        self.f.input.sites[self.row(i).site]
    }

    fn row(self, i: I) -> Row<'f> {
        self.f.draft.get(self.f.draft.group(self.name)[i])
    }

    fn sites(self) -> Table {
        tab(self.len(), JOB, |i| self.row(i).site)
    }

    fn leaf(self) -> resolution::Leaf {
        self.f.cert.leaf(self.name)
    }

    fn add(self, p: &mut Register<'a>, script: impl Task + 'a) {
        task(p, self.name, self.leaf().claim(), script);
    }
}

trait Task {
    fn build(&self, s: &mut Session);
    fn prove(&self, b: &Builder) -> Thm;
}

mod answer;
mod decode;
mod domain;
mod exit;
mod gap;
mod geometry;
mod moves;
mod need;
mod projection;
mod ticket;

impl<'a> Input<'a> {
    pub fn add(
        &self,
        reg: &'a Instance,
        p: &mut Register<'a>,
        keys: Keys,
        cov: raw::Cover,
        claim: Claim,
    ) {
        if self.rows.is_empty() {
            p.add(BAN, claim, |_| {});
            return;
        }

        let draft = self.compile();
        let labels = draft.labels();
        let (pos, versions) = positive::add(&draft, &self.sites, keys, labels, cov, p);
        let cert = draft
            .encode(&self.sites)
            .finish(labels.assign(Tm::var(PAYLOAD, 0)).fields(), PAYLOAD + 32);
        cert.add(p.pack());

        let f = Factory {
            tools: Tools { pos, reg },
            draft: &draft,
            input: self,
            cert: &cert,
            versions,
        };
        answer::add(f, claim, p);
        for &name in draft.groups.keys().flatten() {
            let group = Group { f, name };
            match name {
                DOMAIN => domain::add(group, p),
                GAP => gap::add(group, p),
                TEST => ticket::add(group, p),
                NEED => need::add(group, p),
                EXIT => exit::add(group, p),
                BAR_NEG | PAIR_NEG => geometry::add(group, p),
                _ => unreachable!(),
            }
        }
    }
}

fn task<'a>(p: &mut Register<'a>, name: Name, claim: Claim, script: impl Task + 'a) {
    let script = std::rc::Rc::new(script);
    let run = script.clone();
    p.add(name, claim, move |s| run.build(s));
    p.certify_with(name, move |b| script.prove(b));
}
