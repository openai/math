//! Temporary branches without copying the whole proof context.
//! Proof arena and explanations unaffected.
use super::*;

#[derive(Clone, Default)]
pub(super) struct Trail {
    scope: Option<Rc<()>>,
    log: Vec<Change>,
}

#[derive(Clone)]
enum Change {
    Term(Tm),
    Edge(Tm),
    Sig(Tm),
    Link { members: usize, parents: usize, literal: bool },
}

impl Trail {
    pub(super) fn term(&mut self, t: Tm) {
        if self.scope.is_some() {
            self.log.push(Change::Term(t));
        }
    }

    pub(super) fn edge(&mut self, t: Tm) {
        if self.scope.is_some() {
            self.log.push(Change::Edge(t));
        }
    }

    pub(super) fn sig(&mut self, t: Tm) {
        if self.scope.is_some() {
            self.log.push(Change::Sig(t));
        }
    }

    pub(super) fn link(&mut self, loser: &Class) {
        if self.scope.is_some() {
            self.log.push(Change::Link {
                members: loser.members.len(),
                parents: loser.parents.len(),
                literal: loser.literal.is_some(),
            });
        }
    }
}

fn cut<T>(v: &mut Vec<T>, n: usize) -> Vec<T> {
    v.split_off(v.len() - n)
}

impl Proof {
    fn undo(&mut self, change: Change) {
        match change {
            Change::Term(t) => {
                self.dsu.remove(&t).unwrap();
            }
            Change::Edge(t) => {
                self.dsu.get_mut(&t).unwrap().class.parents.pop().unwrap();
            }
            Change::Sig(t) => {
                let sig = t.node().map(|x| self.find(x));
                assert_eq!(self.sigs.remove(&sig), Some(t));
            }
            Change::Link { members, parents, literal } => {
                let (a, b) = self.merges.pop().unwrap();
                let winner = &mut self.dsu.get_mut(&b).unwrap().class;
                let loser = Class {
                    literal: if literal { winner.literal.take() } else { None },
                    members: cut(&mut winner.members, members),
                    parents: cut(&mut winner.parents, parents),
                };
                let s = self.dsu.get_mut(&a).unwrap();
                s.class = loser;
                s.link = None;
            }
        }
    }

    /// Like refute, but branch hypotheses may have an extra tail after
    /// the branch assumption. Carries those to self as hypotheses
    /// (not necessarily known in the e-graph).
    pub fn refute_more(&mut self, branch: &Proof) {
        let (same, suffix) = branch.hyps().split_at(self.hyps.len());
        assert_eq!(same, self.hyps());
        let (&h, extra) = suffix.split_first().unwrap();
        self.hyps.extend_from_slice(extra);
        self.add(Pf::new(h, zero(), Step::Refute(branch.contra.unwrap())));
    }

    fn branch<E>(&mut self, h: Tm, f: impl FnOnce(&mut Self) -> Result<(), E>) -> Result<Pf, E> {
        assert!(self.queue.is_empty());
        let scope = Rc::new(());
        let scope0 = self.trail.scope.replace(scope.clone());
        let n = self.trail.log.len();
        let contra0 = self.contra;
        let nh = self.hyps.len();

        self.assume(h);
        let r = f(self);
        assert!(self.queue.is_empty());
        assert!(Rc::ptr_eq(self.trail.scope.as_ref().unwrap(), &scope));
        let contra = self.contra;

        self.trail.scope = scope0;
        while self.trail.log.len() > n {
            let change = self.trail.log.pop().unwrap();
            self.undo(change);
        }
        assert_eq!(self.hyps.remove(nh), h);
        self.contra = contra0;

        r?;
        Ok(Pf::new(h, zero(), Step::Refute(contra.expect("branch not closed"))))
    }

    /// In a temporary scope, assume h and invoke f, which must reach
    /// contradiction on success. Do not replace the proof state; further
    /// branching OK. Any extra hypotheses added to the branch become
    /// hypotheses here too (including on Err), but are not automatically
    /// added to outer e-graph knowledge.
    /// Learns h = 0 in outer scope on success. Not panic-safe.
    pub fn disprove<E>(
        &mut self,
        h: Tm,
        f: impl FnOnce(&mut Self) -> Result<(), E>,
    ) -> Result<(), E> {
        let p = self.branch(h, f)?;
        self.add(p);
        Ok(())
    }

    /// Try both branches as in `disprove`, independently, false then true;
    /// outer scope learns contradiction on success.
    pub fn cases<E>(
        &mut self,
        h: Tm,
        mut f: impl FnMut(&mut Self, bool) -> Result<(), E>,
    ) -> Result<(), E> {
        let a = self.branch(h.not(), |p| f(p, false))?;
        let b = self.branch(h, |p| f(p, true))?;
        self.add(a);
        self.add(b);
        assert!(self.contradiction());
        Ok(())
    }
}

#[test]
fn rollback() {
    let x = Tm::var(1, 0);
    let y = Tm::var(1, 1);
    let z = Tm::var(1, 2);
    let mut p = Proof::new(&[x.mux(y, z), z.eqb(x)]);
    let n = p.merges().len();

    let result = p.disprove(x, |p| {
        assert!(p.knows(y));
        p.disprove(x.not(), |_| Ok(()))?;
        Err(false)
    });
    assert_eq!(result, Err(false));
    assert_eq!(p.merges().len(), n);
    assert!(!p.knows(y));

    p.disprove::<()>(y.not(), |p| p.cases(x, |_, _| Ok(()))).unwrap();
    assert!(p.knows(y));
    assert!(!p.contradiction());
}
