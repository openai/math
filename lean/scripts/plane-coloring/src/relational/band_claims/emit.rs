//! Claim induction certificate emission for Lean.
//!
//! This and the rest of the Rust proof generator are untrusted.

use super::*;
use crate::relational_algebra::{Roots, Thm};
use std::collections::{BTreeSet, HashMap};
use std::fmt::{Display, Write as _};

/// Record the metadata read by the `ra_claims` command.
///
/// Each goal a claim name, satisfying Claim::is_goal; nonempty, all predicates distinct.
/// Gets proofs on demand (BFS, once per reachable claim). Each Thm proves
/// the query of the corresponding builder: hypotheses a subset of query.hyps(),
/// conclusion Tm::bool(false). For efficiency you should trim unused hypotheses.
/// Uses the **same** schema as the concrete `ra_instance`.
///
/// As with RA export, final (transformed) proof artifacts are used to generate
/// proofs directly checked by Lean; no external search result is taken on trust.
pub fn emit<'p>(
    roots: &mut Roots,
    problem: &'p Problem,
    goals: &[String],
    mut prove: impl FnMut(&'p str) -> (Builder<'p>, Thm),
) -> Vec<u8> {
    let mut todo = Demands::default();
    let mut done = 0;
    let mut preds = BTreeSet::new();
    assert!(!goals.is_empty());
    for g in goals {
        let c = problem.claim(g);
        assert!(c.is_goal());
        assert!(preds.insert(&c.pred));
        todo.get(g);
    }
    let mut out = Writer { roots, body: String::new() };
    while done < todo.names.len() {
        let (name, _) = problem.claims.get_key_value(&todo.names[done]).unwrap();
        let (b, thm) = prove(name);
        assert_eq!(b.name(), name);
        out.step(&b, thm, &mut todo);
        done += 1;
    }
    let header = format!("claims {} {} {}\n", problem.rank_w, goals.len(), done);
    out.body.insert_str(0, &header);
    out.body.into_bytes()
}

#[derive(Default)]
struct Demands {
    names: Vec<String>,
    ids: BTreeMap<String, usize>,
}

impl Demands {
    fn get(&mut self, name: &str) -> usize {
        *self.ids.entry(name.to_string()).or_insert_with(|| {
            let i = self.names.len();
            self.names.push(name.to_string());
            i
        })
    }
}

struct Writer<'a> {
    roots: &'a mut Roots,
    body: String,
}

/// Which proofs to supply to the RA contradiction theorem.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Use {
    /// One of the three starting bits (valid, guard, negated effect).
    Root(usize),
    /// Scalar fact (#call, #fact).
    Local(usize, usize),
    /// Claim citation (rule index).
    Cite(usize),
}

/// Trim to calls/facts and citations needed to prove the hypotheses.
/// Unused challenge witnesses can just be set to zero.
struct Slice {
    calls: BTreeMap<usize, BTreeSet<usize>>,
    cites: BTreeSet<usize>,
    used: Vec<Use>,
}

/// Extract a cite record.
fn cite_origin(o: &Origin) -> (Atom, &str, Tm) {
    let Origin::Claim(a, name, i) = o else { unreachable!() };
    (*a, name, *i)
}

fn slice(b: &Builder, thm: Thm) -> Slice {
    // Pick a proof for each possible RA hypothesis, preferring facts to cites.
    let q = b.query();
    let mut atom_from = HashMap::new();
    let mut proofs = HashMap::new();
    for k in 0..3 {
        proofs.entry(q.pos[k]).or_insert(Use::Root(k));
    }
    for (i, facts) in b.facts.iter().enumerate() {
        for (j, &fact) in facts.iter().enumerate() {
            match fact {
                Produced::Atom { atom, .. } => {
                    atom_from.insert(atom, (i, j));
                }
                Produced::Scalar { effect, rule, .. } => {
                    let h = rule.map_or(effect, |r| q.rules[r].hyp());
                    proofs.entry(h).or_insert(Use::Local(i, j));
                }
            }
        }
    }
    for (r, o) in b.origins().iter().enumerate() {
        if matches!(o, Origin::Claim(..)) {
            proofs.entry(q.rules[r].hyp()).or_insert(Use::Cite(r));
        }
    }

    // Discover what's needed and close upwards under fact dependencies.
    let mut calls: BTreeMap<_, BTreeSet<_>> = BTreeMap::new();
    let mut cites = BTreeSet::new();
    let mut used = vec![];
    for h in thm.hyps() {
        let u = proofs[&h];
        used.push(u);
        let mut atom = match u {
            Use::Root(_) => continue,
            Use::Local(i, j) => {
                calls.entry(i).or_default().insert(j);
                b.calls()[i].atom
            }
            Use::Cite(r) => {
                cites.insert(r);
                cite_origin(&b.origins()[r]).0
            }
        };
        while atom != b.root() {
            let (i, j) = atom_from[&atom];
            if !calls.entry(i).or_default().insert(j) {
                break;
            }
            atom = b.calls()[i].atom;
        }
    }
    Slice { calls, cites, used }
}

impl Writer<'_> {
    fn word(&mut self, x: impl Display) {
        write!(self.body, "{x} ").unwrap();
    }
    fn line(&mut self) {
        self.body.push('\n');
    }
    fn tm(&mut self, t: Tm) {
        self.roots.term(t);
        self.word(t.id());
    }
    fn bits(&mut self, c: &Claim, mut f: impl FnMut(Tm) -> Tm) {
        self.tm(f(c.rank));
        self.tm(f(c.valid));
        self.tm(f(c.guard));
        self.tm(f(c.effect));
    }

    fn step(&mut self, b: &Builder, thm: Thm, todo: &mut Demands) {
        assert_eq!(thm.concl(), Tm::bool(false));
        self.roots.theorem(thm);
        let Slice { calls, cites, used } = slice(b, thm);

        let c = b.claim();
        self.word("claim");
        self.word(&c.pred);
        self.word(b.key().w());
        self.word(c.ix_w);
        self.word(c.priority);
        self.bits(c, |t| t);
        self.line();

        // Assign dense indices to needed atoms and scalar proofs.
        let mut atoms = HashMap::new();
        let mut proofs = HashMap::new();
        atoms.insert(b.root(), 0);
        for k in 0..3 {
            proofs.insert(Use::Root(k), k);
        }

        self.word(calls.len());
        self.line();
        for (i, js) in calls {
            let call = &b.calls()[i];
            let Node::Var(_, idx) = call.witness.node() else { unreachable!() };
            self.word("call");
            self.word(&call.rule);
            self.word(atoms[&call.atom]);
            self.tm(call.play);
            self.word(idx);
            self.word(js.len());
            self.line();

            for j in js {
                self.word(j);
                match b.facts[i][j] {
                    Produced::Atom { g, atom, decreases } => {
                        self.tm(g);
                        self.word(if decreases { "dec" } else { "atom" });
                        self.word(b.pred(atom));
                        self.tm(atom.key());
                        atoms.insert(atom, atoms.len());
                    }
                    Produced::Scalar { g, effect, .. } => {
                        self.tm(g);
                        self.word("scalar");
                        self.tm(effect);
                        proofs.insert(Use::Local(i, j), proofs.len());
                    }
                }
                self.line();
            }
        }

        self.word(cites.len());
        self.line();
        for r in cites {
            let (atom, claim, ix) = cite_origin(&b.origins()[r]);
            self.word("cite");
            self.word(todo.get(claim));
            self.word(atoms[&atom]);
            self.tm(ix);
            self.bits(b.problem().claim(claim), sub(&[atom.key(), ix]));
            self.line();
            proofs.insert(Use::Cite(r), proofs.len());
        }

        self.word("thm");
        self.word(thm.id());
        self.word(used.len());
        for u in used {
            self.word(proofs[&u]);
        }
        self.line();
    }
}
