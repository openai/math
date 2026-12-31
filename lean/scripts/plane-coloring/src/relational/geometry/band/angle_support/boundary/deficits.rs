//! For edge tasks, demanding explicit exclusions before each angular job.
//! Only for (context,symbol) pairs which pass the static test and match
//! a demanded selector but aren't in the angular input.

use super::*;
use std::{cell::OnceCell, collections::HashSet};

const NAME: &str = "E.Boundary.Ban";

pub(super) struct BackwardPass {
    a: Adapter,
    rw: usize,
    feasible: Program,
    cache: Vec<OnceCell<Column>>,
    eval: [matching::Evaluator; 3],
}

// Link spine is the first 7 bits of context. The E.SymStatic scalar
// conditions depend on context only through this.
const SPINE: usize = 7;

impl BackwardPass {
    fn feasible(&self, k: &Bv) -> &Column {
        let sp = k.resize(SPINE);
        self.cache[sp.to_usize()].get_or_init(|| {
            let n = 1 << self.a.xw;
            let ctx = Column::from_fn(self.a.kw, n, |_| sp.resize(self.a.kw));
            let x = Column::from_fn(self.a.xw, n, |j| Bv::new(self.a.xw, j));
            let y = self.feasible.eval(n, &[&ctx, &x]).pop().unwrap();
            let mut out = Column::new(self.a.xw);
            for j in 0..n {
                if y.word(j, 0) != 0 {
                    out.push(&x.get(j));
                }
            }
            out
        })
    }

    pub(super) fn demand(&self, tasks: Vec<Task>) -> (String, Column) {
        let a = self.a;
        let mut tokens = Column::new(a.kw + a.xw + self.rw);
        for task in tasks {
            if task.sels.is_empty() {
                continue;
            }
            assert_eq!(task.inputs.w(), a.xw);
            let inputs: HashSet<_> = task.inputs.iter().collect();
            let mut todo = Column::new(a.xw);
            for x in self.feasible(&task.key).iter() {
                if !inputs.contains(&x) {
                    todo.push(&x);
                }
            }
            let mut matches = vec![false; todo.len()];
            for (kind, eval) in Kind::ALL.into_iter().zip(&self.eval) {
                let sels: Vec<_> =
                    task.sels.iter().filter(|s| s.kind() == kind).map(|s| s.pack()).collect();
                eval.run(&task.key, &sels, &todo, |_, j| matches[j] = true);
            }
            let low = Bv::new(self.rw, task.base);
            for (j, m) in matches.into_iter().enumerate() {
                if m {
                    tokens.push(&task.key.app(&todo.get(j)).app(&low));
                }
            }
        }
        (NAME.to_string(), tokens)
    }
}

fn add(pack: &mut Pack, a: Adapter, ix_w: usize, rank: Tm, valid: Tm, k: Tm, x: Tm, full: bool) {
    let claim = Claim {
        pred: a.sym.to_string(),
        ix_w,
        rank,
        priority: 0,
        valid,
        guard: pack.schema().key(a.sym).eqb(x.app(k)),
        effect: Tm::bool(false),
    };
    pack.add(NAME, claim, move |s| {
        if !full {
            s.scan(s.ix());
        }
        s.invoke(s.root());
    });
}

pub(super) fn register_full(pack: &mut Pack, i: &Instance, a: Adapter) -> BackwardPass {
    let rw = pack.rank_w();
    let w = a.kw + a.xw + rw;
    let ix = Tm::var(w, 1);
    add(
        pack,
        a,
        w,
        ix.resize(rw),
        Tm::bool(true),
        ix.extract(rw + a.xw, a.kw),
        ix.extract(rw, a.xw),
        true,
    );

    let r = i.schema.rule(a.projection);
    assert_eq!((r.play_w, r.wit_w), (0, 0));
    let ok = Tm::all(
        &r.facts
            .iter()
            .map(|f| {
                let crate::relational_rules::What::Scalar(t) = f.what else { panic!() };
                f.guard.not().or(t)
            })
            .collect::<Vec<_>>(),
    );
    let k = Tm::var(a.kw, 0);
    let x = Tm::var(a.xw, 1);
    let ok = crate::band_claims::sub(&[x.app(k), Tm::zero(0), Tm::zero(0)])(ok);
    BackwardPass {
        a,
        rw,
        feasible: Program::new(&[k, x], &[ok]),
        cache: (0..1 << SPINE).map(|_| OnceCell::new()).collect(),
        eval: a.evaluators(),
    }
}

/// Compact pass: keep minimum demanded stamp per key.
/// Two-level table indexing by context then (context-index,symbol).
#[derive(Clone, Copy)]
pub(super) struct Deficit {
    ctxs: Table,
    bans: Table,
}

impl Deficit {
    pub(super) fn cite(self, s: &mut Session, atom: Atom, a: Adapter) {
        let (k, x) = a.split(s.schema().key(a.sym));
        let ix = self.bans.rank(self.ctxs.rank(k).app(x));
        s.cite_dynamic(atom, NAME, ix);
    }
}

pub(super) fn register(pack: &mut Pack, a: Adapter) -> Deficit {
    let rw = pack.rank_w();
    let demands = pack.prev().unwrap().sorted(NAME, a.kw + a.xw + rw);

    let mut ks = Column::new(a.kw);
    let mut xs = Column::new(a.xw);
    let mut ids = Vec::new();
    let mut ranks = Column::new(rw);
    for row in demands.iter() {
        let k = row.extract(rw + a.xw, a.kw);
        let x = row.extract(rw, a.xw);
        if ks.len() == 0 || ks.get(ks.len() - 1) != k {
            ks.push(&k);
        } else if xs.get(xs.len() - 1) == x {
            continue;
        }
        xs.push(&x);
        ids.push(ks.len() - 1);
        ranks.push(&row.resize(rw));
    }
    drop(demands);
    let ctxs = Table::intern(ks);
    let w = ctxs.bits();
    let bans =
        Table::intern(Column::from_fn(w + a.xw, xs.len(), |j| Bv::new(w, ids[j]).app(&xs.get(j))));

    let ix = Tm::var(bans.bits(), 1);
    let row = bans.row(ix);
    add(
        pack,
        a,
        ix.w(),
        Table::intern(ranks).row(ix),
        ix.below(bans.n()),
        ctxs.row(row.extract(a.xw, w)),
        row.resize(a.xw),
        false,
    );

    Deficit { ctxs, bans }
}
