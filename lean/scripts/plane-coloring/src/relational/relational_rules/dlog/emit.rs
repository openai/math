//! Emit scalar checks and metadata for Lean proof generator.

use super::*;
use std::fmt::Write;

/// Scalar key/rank terms as functions of a fact index.
struct Ledger {
    n: usize,
    key: Tm,
    rank: Tm,
}

fn rows(c: Column) -> Tm {
    let i = Tm::index(c.len());
    Table::intern(c).row(i)
}

struct Emit<'a> {
    roots: &'a mut Roots,
    output: String,
}

impl Emit<'_> {
    fn term(&mut self, t: Tm) -> usize {
        self.roots.term(t);
        t.id()
    }

    fn check(&mut self, n: usize, prop: Tm) -> usize {
        let proof = Thm::check(n, &[], prop);
        self.roots.theorem(proof);
        proof.id()
    }

    fn block(
        &mut self,
        off: usize,
        b: process::Block,
        ledgers: &[Ledger],
        by: &BTreeMap<String, usize>,
    ) {
        let out = &ledgers[by[&b.rule.concl.pred]];
        let n = b.args.len();
        let w = bits(out.n);
        let j = Tm::index(n).resize(w).add(Tm::nat(w, off));
        let key = out.key.at(j);
        let rank = out.rank.at(j);
        let args = rows(b.args);
        let arg_t = self.term(args);
        let mut subst = Tm::subst_fn(|_| args);
        let concl = subst(b.rule.concl.key);

        let concl_t = self.term(concl);
        let eq = self.check(n, key.eqb(concl));
        writeln!(self.output, "{n} {} {arg_t} {concl_t} {eq} {}", b.name, b.rule.premises.len())
            .unwrap();
        let mut refs = b.refs.into_iter();
        for premise in b.rule.premises {
            match premise {
                Premise::Scalar(t) => {
                    let proof = self.check(n, subst(t));
                    writeln!(self.output, "scalar {proof}").unwrap();
                }
                Premise::Atom(a) => {
                    let idx = by[&a.pred];
                    let cite = &ledgers[idx];
                    let ptr = rows(refs.next().unwrap());
                    let wanted = subst(a.key);
                    let ptr_t = self.term(ptr);
                    let want_t = self.term(wanted);
                    let bound = self.check(n, ptr.below(cite.n));
                    let eq = self.check(n, cite.key.at(ptr).eqb(wanted));
                    let lt = self.check(n, cite.rank.at(ptr).ult(rank));
                    writeln!(self.output, "cite {idx} {ptr_t} {want_t} {bound} {eq} {lt}").unwrap();
                }
            }
        }
    }

    fn families(mut self, families: Vec<process::Family>, goal: &str) -> String {
        let rank_w = families[0].rank.w();
        let mut ledgers = vec![];
        let mut data = vec![];
        let mut by = BTreeMap::new();
        for f in families {
            by.insert(f.pred.clone(), ledgers.len());
            ledgers.push(Ledger { n: f.key.len(), key: rows(f.key), rank: rows(f.rank) });
            data.push((f.pred, f.blocks));
        }
        writeln!(self.output, "{} {rank_w} {}", by[goal], ledgers.len()).unwrap();

        for (l, (pred, blocks)) in ledgers.iter().zip(data) {
            let key_t = self.term(l.key);
            let rank_t = self.term(l.rank);
            writeln!(self.output, "{pred} {} {} {key_t} {rank_t} {}", l.key.w(), l.n, blocks.len())
                .unwrap();
            let mut off = 0;
            for block in blocks {
                let n = block.args.len();
                self.block(off, block, &ledgers, &by);
                off += n;
            }
        }
        self.output
    }
}

impl Log {
    /// Diagnostic replay, slice to the stated goal predicate
    /// (width zero), request RA exports, and return metadata string
    /// for `ra_forward`. Separately use `Instance::emit` with the
    /// same Roots/Instance, for the prior `ra_instance` command.
    pub fn finish(self, goal: &str, roots: &mut Roots) -> String {
        Emit { roots, output: String::new() }.families(self.slice(goal), goal)
    }
}
