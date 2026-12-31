//! Same layered plan for retrograde, untrusted as usual.
//!
//! Sort requests lexicographically. At each depth, tests work already
//! on prefixes; only try one representative. Calls `Program` for
//! computed keys and `Decision` for negative tests.
use super::*;
use std::cell::OnceCell;

type Reply = Vec<(String, Column)>;

struct Check {
    index: Vec<I>,
    test: crate::relational_algebra::Decision,
}

impl Check {
    fn run(&self, reply: &mut Reply, tokens: &Column, ports: &Column, mut survive: impl FnMut(I)) {
        self.test.eval(tokens.len(), &[tokens, ports], |i, block| {
            if let Some((j, k)) = block {
                reply[self.index[j]].1.push(&k.unwrap());
            } else {
                survive(i);
            }
        });
    }
}

struct Plan {
    left: crate::relational_algebra::Program,
    out: Vec<(String, I)>,
    lease: I,
    base: Check,
    levels: Vec<Check>,
}

/// Vote invocation in full pack: given token ix and extension port b,
/// fill the rest of the query variables by reading off equalities.
fn inputs(d: &crate::band_claims::Builder, b: Tm) -> Vec<Tm> {
    fn rhs(t: Tm) -> Tm {
        let crate::relational_algebra::Node::Eq(_, v) = t.node() else { unreachable!() };
        v
    }
    let mut args: Vec<_> = d.vars().iter().map(|x| Tm::zero(x.w())).collect();
    args[0] = rhs(d.claim().guard);
    args[1] = d.ix();
    let [a, g, x, y]: [Tm; 4] = d.query().pos[3..7].try_into().unwrap();
    let vals = [a, g, x, y].map(rhs).map(crate::band_claims::sub(&args));
    let [a, g, x, y] = vals;
    args[2] = Tm::pack(&[b, a, g, x, y]);
    args
}

impl Plan {
    fn new(d: &crate::band_claims::Builder) -> Self {
        let q = d.query();
        let Keys { lease, levels, .. } = keys(d);
        let b = Tm::var(PORT, 0);
        let args = inputs(d, b);
        let mut at = crate::band_claims::sub(&args);
        let vars = [d.ix(), b];

        let cols: Vec<_> = std::iter::once(lease)
            .chain(levels.iter().map(|x| x.0))
            .map(&mut at)
            .map(crate::joins::quick::norm)
            .collect();
        let left = crate::relational_algebra::Program::new(&[d.ix()], &cols);
        let out = d
            .origins()
            .iter()
            .map(|o| {
                let crate::band_claims::Origin::Claim(_, n, t) = o else { unreachable!() };
                (n.clone(), t.w())
            })
            .collect();
        let mut check = |why| {
            let ids = tests(q, why);
            let (test, map) = crate::joins::quick::decision(
                &vars,
                ids.iter().map(|&i| {
                    let r = q.rules[i];
                    (at(r.hyp()), Some(at(r.key)))
                }),
            );
            Check { test, index: map.into_iter().map(|j| ids[j]).collect() }
        };
        Plan {
            left,
            out,
            lease: tests(q, Lease)[0],
            base: check(Base),
            levels: levels.iter().map(|x| check(x.1)).collect(),
        }
    }

    fn run(&self, f: &EdgeData, tokens: &Column) -> Reply {
        let mut out: Reply = self.out.iter().map(|(n, w)| (n.clone(), Column::new(*w))).collect();

        // Base test, then sort the remainder.
        let mut keep = vec![];
        let zero = Column::from_fn(PORT, tokens.len(), |_| Bv::zero(PORT));
        self.base.run(&mut out, tokens, &zero, |i| keep.push(i));

        let cols = self.left.eval(tokens.len(), &[tokens]);
        for c in cols.iter().rev() {
            c.sort(&mut keep);
        }

        // At a level we carry candidate pairs (vote prefix, extension port).
        // Prefix identified by left index of its group, [i, ends[i]).
        let mut pairs = vec![];
        let mut ends = vec![keep.len(); keep.len()];

        // First level: just Lease token.
        let mut i = 0;
        while i < keep.len() {
            let t = cols[0].get(keep[i]);
            out[self.lease].1.push(&t);
            let v = t.to_usize();
            for p in &f.frontier[v >> 8].1[(v >> 1) & 127][v & 1] {
                pairs.push((i, p.i | (p.g.0 << CTX)));
            }
            let mut j = i + 1;
            while j < keep.len() && cols[0].cmp_at(keep[i], keep[j]).is_eq() {
                j += 1;
            }
            ends[i] = j;
            i = j;
        }

        for (c, test) in cols[1..].iter().zip(&self.levels) {
            if pairs.is_empty() {
                break;
            }

            // Refine prefix groups.
            let mut child = vec![0; ends.len()];
            let mut i = 0;
            while i < ends.len() {
                let hi = ends[i];
                while i < hi {
                    let mut j = i + 1;
                    while j < hi && c.cmp_at(keep[i], keep[j]).is_eq() {
                        j += 1;
                    }
                    child[i] = j;
                    i = j;
                }
            }
            let mut rows = vec![];
            for (mut i, p) in pairs {
                let hi = ends[i];
                while i < hi {
                    rows.push((i, p));
                    i = child[i];
                }
            }
            pairs = vec![];
            let t = Column::from_fn(tokens.w(), rows.len(), |j| tokens.get(keep[rows[j].0]));
            let ports = Column::from_fn(PORT, rows.len(), |j| Bv::new(PORT, rows[j].1));
            test.run(&mut out, &t, &ports, |j| pairs.push(rows[j]));
            ends = child;
        }
        assert!(pairs.is_empty());
        out
    }
}

pub(super) fn custom<'a>(p: &mut Pack<'a>, f: &'a EdgeData) {
    let plan = OnceCell::new();
    p.custom(CLAIM, move |p, _, tokens| {
        plan.get_or_init(|| Plan::new(&p.build(CLAIM))).run(f, tokens)
    });
}
