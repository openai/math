//! Rectangle cover proof compilation. Direct RA scalar proofs:
//!
//! * Unary checks establish facts about one cursor at a time (e.g. a
//!   slot's geometry spec, a witness row in a join).
//! * Equational reasoning composes these with hypotheses, existential
//!   responses from actual bars, and cursor rules like eqjoin coverage.
//!
//! This code only generates proof requests; validity depends (among
//! other things) on all unary checks indeed holding, proved in Lean.

use super::*;
use crate::relational_algebra::{Proof, Thm};

mod meet;
use meet::*;

/// Helpers to script a direct scalar proof.
trait Script {
    /// In both b branches, both imply h
    fn split_goal(&mut self, b: Tm, h: Tm, f: impl FnMut(&mut Self, bool));
    fn use_thm(&mut self, th: Thm, args: &[Tm]) -> Tm;
    /// If i is (already known) valid cursor into n, learn
    /// ok[X->i] by checking ok at all n rows.
    fn check(&mut self, n: I, i: Tm, ok: Tm);
}

impl Script for Proof {
    fn split_goal(&mut self, b: Tm, h: Tm, mut f: impl FnMut(&mut Self, bool)) {
        self.disprove::<()>(h.not(), |p| {
            p.cases(b, |p, c| {
                f(p, c);
                assert!(p.knows(h));
                Ok(())
            })
        })
        .unwrap();
        assert!(self.knows(h));
    }

    fn use_thm(&mut self, th: Thm, args: &[Tm]) -> Tm {
        self.learn(th, |v| {
            let crate::relational_algebra::Node::Var(_, i) = v.node() else { unreachable!() };
            args[i]
        })
    }

    fn check(&mut self, n: I, i: Tm, ok: Tm) {
        self.check_at(n, i, &[], ok);
    }
}

fn vars<const N: usize>(w: [I; N]) -> [Tm; N] {
    from_fn(|i| Tm::var(w[i], i))
}
fn either(a: Tm, b: Tm) -> Tm {
    a.or(b)
}
fn implies(a: Tm, b: Tm) -> Tm {
    a.not().or(b)
}
fn le(a: Tm, b: Tm) -> Tm {
    b.ult(a).not()
}

/// Literal hint column at current row, computed ourselves. Unary.
fn hint(n: I, code: Tm) -> Tm {
    Table::intern(Table::map(n, code).data()).row(Tm::index(n))
}
mod canvas;

use crate::band_claims::{Builder, Claim};
use crate::relational_rules::Instance;
use canvas::Pattern;

const GAP: I = 4;
const FRAME: I = 11;

struct Kit<'a> {
    meta: canvas::Meta,
    registry: &'a Instance,
    keys: Keys,
    // Spec per graph
    sp: Table,
    gap: Table,
    frames: [Table; 2],
    side: Table,
    // earliest stamp per spine
    first: Table,
}

#[derive(Clone, Copy)]
struct Slot {
    graph: Tm,
    bar: Tm,
    end: I, // endpoint index
    mid: I, // middle index
}

impl Kit<'_> {
    fn cover(&self) -> Cover {
        self.meta.cover
    }

    fn slots(&self, c: Tm) -> Vec<Slot> {
        let mut v = vec![];
        for end in 0..2 {
            for mid in 0..2 {
                for s in &self.meta.slots[end][mid] {
                    v.push(Slot { end, mid, graph: s.graph.row(c), bar: s.bar.row(c) });
                }
            }
        }
        v
    }

    fn pattern(&self, b: &Builder) -> Pattern {
        let shot = b.key().extract(SCENE, SHOT);
        let sq = b.key().extract(0, SQ);
        let z = shot.extract(0, ZONE);
        let d = self.cover().diag(sq, z);
        Pattern {
            sq,
            z,
            t: self.keys.open.row(b.ix()),
            c: self.cover().contexts.rank(sq.app(z)),
            end: unpack(shot, d, 0),
            mid: unpack(shot, d, 1),
        }
    }

    fn field(&self, name: &str, args: &[Tm]) -> Tm {
        self.registry.scalars[name].at(args)
    }

    /// Claim builder interactions with geometric rules.
    fn challenge(&self, b: &mut Builder) {
        let p = self.pattern(b);
        b.project(b.root(), "T.sym_facts");
        for slot in self.slots(p.c) {
            let step = b.call(b.root(), "T.bar", Tm::zero(1).app(slot.bar));
            b.cite(step.atoms[0], RWL, p.t.app(self.sp.row(slot.graph)));
        }
    }
}

mod context;
mod graph;

impl Kit<'_> {
    fn certify(&self, b: &Builder, d: &dict::Dict, death: Table) -> Thm {
        let hyps = b.query().hyps();
        let mut p = Proof::new(&hyps);
        let mut seams = hyps;
        let s = self.pattern(b);
        let diag = self.cover().diagonal.row(s.c);

        // Bit slicing/reassembly identities throughout these terms.
        let zone = self.zone(s);
        seams.push(zone);
        crate::joins::saturate(&mut p, &seams);
        assert!(p.knows(zone)); // by T.sym_facts

        // Address the context.
        seams.extend(self.context(&mut p, b));

        // We want an edge for each slot.
        let mut todo = vec![];
        for (i, slot) in self.slots(s.c).into_iter().enumerate() {
            let y = b.calls()[i + 1].witness;
            let g = slot.graph;
            // By T.bar and E.RWL, this witness survived through open.
            let valid = self.graph_cond(death, g, y, s.t);
            // Its pipes pull back to the shot's actual pipes there.
            let [x, z] = self.transfer(g, y);
            let pull = x.eqb(s.end[slot.end]).and(z.eqb(s.mid[slot.mid]));
            todo.push((g, y, valid, pull));
            seams.extend([valid, pull]);
        }

        // Make the above facts available and apply the graph lemma.
        let graph = self.graph_lemma(death);
        crate::joins::saturate(&mut p, &seams);
        for (g, y, valid, pull) in todo {
            assert!(p.knows(valid));
            p.use_thm(graph, &[g, y, s.t]);
            p.split_goal(diag, pull, |p, _| {
                p.split_goal(self.side.row(g), pull, |_, _| {});
            });
        }

        // Rectangle cover. Finish via shot unpack/repack and diag split.
        s.apply(&mut p, self.meta.prove(d));
        p.cases::<()>(diag, |p, _| {
            crate::joins::saturate(p, &seams);
            assert!(p.knows(b.claim().effect));
            Ok(())
        })
        .unwrap();
        p.prove(Tm::bool(false))
    }
}

fn no_sites(b: &Builder, keys: Keys) -> Thm {
    let mut p = Proof::new(&b.query().hyps());
    let n = keys.n();
    let ix = p.bound(b.ix(), n);
    p.check(n, ix, b.claim().valid.subst(|_| Tm::index(n).resize(JOB)).not());
    p.prove(Tm::bool(false))
}

pub(super) fn install<'a>(
    k: &'a BandData,
    registry: &'a Instance,
    p: &mut Register<'a>,
    keys: Keys,
    d: dict::Dict,
    cover: Cover,
    claim: Claim,
) {
    if !d.used.contains(&true) {
        p.add(RAW, claim, |_| ());
        p.certify_with(RAW, move |b| no_sites(b, keys));
        return;
    }

    let n = d.graphs.len();
    let kit = std::rc::Rc::new(Kit {
        meta: canvas::Meta::new(&d, cover),
        registry,
        keys,
        sp: tab(n, SP, |i| d.graphs[i].spec.sp),
        gap: tab(n, GAP, |i| d.graphs[i].spec.gap),
        frames: from_fn(|r| tab(n, FRAME, |i| d.graphs[i].spec.g[r].0)),
        side: tab(n, 1, |i| d.graphs[i].spec.r),
        first: tab(d.first.len(), RANK_W, |i| d.first[i]),
    });
    let builder = kit.clone();
    p.add(RAW, claim, move |s| builder.challenge(s));
    p.certify_with(RAW, move |b| kit.certify(b, &d, edge::rlist::death(&k.edge)));
}
