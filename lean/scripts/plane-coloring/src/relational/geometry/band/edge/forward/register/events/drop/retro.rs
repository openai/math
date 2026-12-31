//! Native simulation of joins for retrograde demand.
//!
//! Solver symbols pattern-match spines, mask marks in node frames,
//! zones, and wishes directly. Share the candidate set of all events
//! with same left requirement. Then dynamic blockers stage by stage,
//! evaluating keys explicitly. These shortcuts only need to predict
//! enough citations for the later RA proof.

use super::*;
use crate::band_claims::{BatchId, Origin};
use crate::relational_algebra::{DHashMap, Program};
use std::{cell::OnceCell, ops::Range};

/// Blockers with this priority mark (usually zero or one).
struct Testers(Vec<(String, usize, Program)>);

impl Testers {
    fn new(b: &Builder, stage: Stage) -> Self {
        Self(
            stage
                .ids(b)
                .into_iter()
                .map(|i| {
                    let d = &b.query().cfg.dynamic[&i];
                    let Origin::Claim(_, name, _) = &b.origins()[i] else {
                        unreachable!();
                    };
                    let key = Tm::var(d.inputs[0].w(), 0);
                    let rank = Tm::var(RANK_W, 1);
                    let (ok, t) = d.computed(&[key, Tm::bool(true), rank]);
                    (name.clone(), key.w(), Program::new(&[key, rank], &[ok, t]))
                })
                .collect(),
        )
    }

    fn filter<T>(&self, replies: &mut Replies, rows: &mut Vec<T>, key: impl Fn(&T) -> u128) {
        for (name, w, p) in &self.0 {
            if rows.is_empty() {
                return;
            }
            let mut ids = DHashMap::default();
            let mut keys = Column::new(*w);
            let index: Vec<_> = rows
                .iter()
                .map(|x| {
                    let k = key(x);
                    *ids.entry(k).or_insert_with(|| {
                        keys.push(&Bv::from_fn(*w, |i| (k >> (64 * i)) as u64));
                        keys.len() - 1
                    })
                })
                .collect();
            drop(ids);

            let ranks = Column::from_fn(RANK_W, keys.len(), |_| replies.rank.clone());
            let out = p.eval(keys.len(), &[&keys, &ranks]);
            let pass = |i| out[0].word(i, 0) != 0;
            let mut it = index.into_iter();
            rows.retain(|_| pass(it.next().unwrap()));

            let bad: Vec<_> = (0..keys.len()).filter(|&i| !pass(i)).collect();
            if !bad.is_empty() {
                replies.sink.push((name.clone(), out[1].select(&bad)));
            }
        }
    }
}

struct Replies<'a> {
    rank: &'a Bv,
    sink: Vec<(String, Column)>,
}

struct Query {
    rows: Program,
    test: Test,
    offsets: Vec<I>,
    masks: Table,

    has: Testers,
    note: Testers,
    root: Testers,
    pair: Testers,
    left: Testers,
    right: Testers,
    full: Testers,
}

type Key = u128;

fn sp(k: Key) -> I {
    k as I & ((1 << SP) - 1)
}

fn port(k: Key, i: I) -> Port {
    let p = (k >> (SP + PORT * i)) as I;
    Port { i: p & ((1 << CTX) - 1), g: G((p >> CTX) & 2047) }
}

fn root(k: Key) -> Key {
    L::root(sp(k)).pack()
}

fn side(k: Key, i: I) -> Key {
    let m = ((1 << PORT) - 1) << (SP + PORT * (1 - i));
    (k & !m) | (root(k) & m)
}

fn symbol(k: Key, y: I) -> Key {
    k | ((y as Key) << LINK)
}

fn pipe_key(t: I, q: I) -> Key {
    ((t << 10) | q) as Key
}

fn pipe_note(k: Key, i: I, q: I) -> Key {
    let z = book().sp[sp(k)][i];
    port(k, i).i as Key | (pipe_key(z.t, q) << CTX)
}

fn pipe_pair(k: Key, i: I, y: Ray) -> Key {
    let z = book().sp[sp(k)][i];
    let p = port(k, i);
    pipe_note(k, i, p.pivot(z))
        | ((p.g.gap(y.gap(i)) as Key) << (CTX + 12))
        | (pipe_key(z.t, p.g.p(z.t, y.q[i])) << (CTX + 16))
}

impl Query {
    fn new(b: &Builder, test: Test, ops: Ops, masks: Table) -> Self {
        // Map token to (link, test selector).
        let crate::relational_algebra::Node::Eq(_, k) = b.claim().guard.node() else {
            unreachable!()
        };
        let p = b.calls()[0].play;
        let selector = match test {
            Zone => p,
            Want => Tm::zero(0),
            Mark(_) => ops.mask.at(p.extract(1, CTX)),
        };
        let rows = Program::new(&[b.ix()], &[k, selector]);

        let mut offsets = vec![0];
        for rs in source().rays() {
            offsets.push(offsets.last().unwrap() + rs.len());
        }
        let get = |stage| Testers::new(b, stage);
        Self {
            rows,
            test,
            offsets,
            masks,
            has: get(Has),
            note: get(Note),
            root: get(Root),
            pair: get(PairNote),
            left: get(Left),
            right: get(Right),
            full: get(Full),
        }
    }

    fn range(&self, k: Key) -> Range<I> {
        self.offsets[sp(k)]..self.offsets[sp(k) + 1]
    }

    fn candidates(&self, replies: &mut Replies, f: &EdgeData, left: &[(Key, I)]) -> Vec<(I, I)> {
        let mut out = vec![];
        if let Mark(s) = self.test {
            let i = s as I;
            let ty_of = |j: I| book().sp[sp(left[j].0)][i].t;
            let mask = self.masks.data();
            let mut eligible = vec![];
            for (j, &(_, m)) in left.iter().enumerate() {
                for q in 0..ty(ty_of(j)).p.len() {
                    if mask.word((m << 10) | q, 0) != 0 {
                        eligible.push((j, q));
                    }
                }
            }
            // Request symbol losses even for eligible pipes which turn out
            // to have no matching rays.
            self.note.filter(replies, &mut eligible, |&(j, q)| pipe_note(left[j].0, i, q));
            for group in eligible.chunk_by(|a, b| a.0 == b.0) {
                let j = group[0].0;
                let k = left[j].0;
                let inv = port(k, i).g.inv();
                let mut raw = [false; 1024];
                for &(_, q) in group {
                    raw[inv.p(ty_of(j), q)] = true;
                }
                for y in self.range(k) {
                    if raw[rays()[y].q[i]] {
                        out.push((j, y));
                    }
                }
            }
        } else {
            for (j, &(k, d)) in left.iter().enumerate() {
                for y in self.range(k) {
                    let hit =
                        if self.test == Zone { rays()[y].d == d } else { f.wants[y] & 1 != 0 };
                    if hit {
                        out.push((j, y));
                    }
                }
            }
        }
        out
    }

    fn run(&self, f: &EdgeData, id: &BatchId, tokens: &Column) -> Vec<(String, Column)> {
        let mut replies = Replies { rank: &id.rank, sink: vec![] };
        let i = self.test.left() as I;

        let mut events = {
            let cols = self.rows.eval(tokens.len(), &[tokens]);
            (0..tokens.len())
                .map(|j| {
                    let k = (cols[0].word(j, 0) as Key) | ((cols[0].word(j, 1) as Key) << 64);
                    let sel = cols[1].get(j).to_usize();
                    (k, sel)
                })
                .collect::<Vec<_>>()
        };
        self.has.filter(&mut replies, &mut events, |&(k, _)| k);

        // Group by left test.
        let group = |(k, sel)| (side(k, i), sel);
        events.sort_unstable_by_key(|&e| (group(e), e));
        let groups: Vec<_> = events.chunk_by(|&a, &b| group(a) == group(b)).collect();
        let left: Vec<_> = groups.iter().map(|g| group(g[0])).collect();

        let mut rows = self.candidates(&mut replies, f, &left);
        self.root.filter(&mut replies, &mut rows, |&(j, y)| symbol(root(left[j].0), y));
        self.pair.filter(&mut replies, &mut rows, |&(j, y)| pipe_pair(left[j].0, i, rays()[y]));
        self.left.filter(&mut replies, &mut rows, |&(j, y)| symbol(left[j].0, y));

        let mut qs = vec![];
        for (j, y) in rows {
            for &(k, _) in groups[j] {
                qs.push((k, y));
            }
        }
        self.right.filter(&mut replies, &mut qs, |&(k, y)| symbol(side(k, 1 - i), y));
        self.full.filter(&mut replies, &mut qs, |&(k, y)| symbol(k, y));
        assert!(qs.is_empty(), "missing blocker {:?}", qs.first());
        replies.sink
    }
}

pub(super) fn register<'a>(
    p: &mut Pack<'a>,
    f: &'a EdgeData,
    i: &Instance,
    name: &str,
    test: Test,
    ops: Ops,
) {
    if p.prev().is_none() {
        let query = OnceCell::new();
        let masks = i.args.tables["treeMasks"];
        p.custom(name, move |pack, id, tokens| {
            let q = query.get_or_init(|| Query::new(&pack.build(&id.name), test, ops, masks));
            q.run(f, id, tokens)
        });
    }
}
