//! Deterministic closure (cone) of bound columns.
//!
//! Normalize concatenations/projections and positive equations first.
//! We have "atoms": pieces of words that we want to pin (bind to a column
//! expression). Every original term is a pack of such pieces and literals.
//! Gates express functional dependencies, e.g. a lookup from one pack
//! computes another. Whenever all inputs are pinned, we can bind the
//! outputs. For already-bound outputs, we get a residual filter.
//!
//! If columns X pin a set A and columns Y pin a set B, a hypothetical
//! assignment witnesses rows in X and Y whose computed values on A∩B
//! agree. So we can equi-join these rows on (some of) that key. And having
//! tested the residual filters, we can in fact expect agreement on the
//! full overlap if those some key atoms generate A∩B by gate applications.
//!
//! Here and throughout, pinning does *not* require existential consistency
//! of the rows. The proof direction is assignment → row; filters expose
//! particular inconsistencies, but we can always choose not to filter.

use crate::relational_algebra::{DHashMap, Node, Tm};
use std::rc::Rc;

pub(crate) type Atom = usize;

/// Pack syntax. No empty internal nodes.
#[derive(Clone)]
pub(crate) struct Pack {
    pub w: usize,
    pub kind: Kind,
}

#[derive(Clone)]
pub(crate) enum Kind {
    Const(Tm),
    Atom(Atom),
    Cat(Rc<(Pack, Pack)>), // hi, lo
}

impl Pack {
    fn visit(&self, f: &mut impl FnMut(Atom)) {
        match &self.kind {
            Kind::Const(_) => (),
            Kind::Atom(a) => f(*a),
            Kind::Cat(p) => {
                p.1.visit(f);
                p.0.visit(f);
            }
        }
    }

    pub fn atoms(&self) -> Vec<Atom> {
        let mut out = Vec::new();
        self.visit(&mut |a| out.push(a));
        out.sort_unstable();
        out.dedup();
        out
    }

    /// Instantiate a packed expression from bound atoms.
    fn value(&self, col: &[Option<Tm>]) -> Option<Tm> {
        match &self.kind {
            Kind::Const(x) => Some(*x),
            Kind::Atom(a) => col[*a],
            Kind::Cat(p) => Some(p.0.value(col)?.app(p.1.value(col)?)),
        }
    }

    /// Conversely, propagate a packed expression to atoms.
    /// Report residual checks in checks.
    fn bind(&self, col: &mut [Option<Tm>], expr: Tm, checks: &mut Vec<Tm>) {
        assert_eq!(expr.w(), self.w);
        let old = match &self.kind {
            Kind::Const(x) => *x,
            Kind::Atom(a) => match col[*a] {
                Some(x) => x,
                None => {
                    col[*a] = Some(expr);
                    return;
                }
            },
            Kind::Cat(p) => {
                p.1.bind(col, expr.extract(0, p.1.w), checks);
                p.0.bind(col, expr.extract(p.1.w, p.0.w), checks);
                return;
            }
        };
        if old != expr {
            checks.push(old.eqb(expr));
        }
    }
}

struct Gate {
    input: Vec<Atom>,
    output: Vec<Atom>,
    out: Pack,
    op: Node<Pack>,
}

/// Cone network for one branch.
pub(crate) struct Network {
    /// Representatives (also in words).
    pub atoms: Vec<Tm>,
    pub words: DHashMap<Tm, Pack>,
    gates: Vec<Gate>,
    uses: Vec<Vec<usize>>,
}

impl Network {
    pub fn new(atoms: Vec<Tm>, words: DHashMap<Tm, Pack>) -> Self {
        Self { uses: vec![vec![]; atoms.len()], atoms, words, gates: vec![] }
    }

    /// Add the functional dependency term := op(children).
    pub fn add_gate(&mut self, term: Tm) {
        let out = self.words[&term].clone();
        let mut input = vec![];
        let op = term.node().map(|t| {
            let p = &self.words[&t];
            p.visit(&mut |a| input.push(a));
            p.clone()
        });
        input.sort_unstable();
        input.dedup();
        for &a in &input {
            self.uses[a].push(self.gates.len());
        }
        self.gates.push(Gate { input, output: out.atoms(), out, op });
    }

    /// Gates reachable from seeds, in firing order. The marked array is
    /// expanded to its closure.
    fn fire(&self, mark: &mut [bool]) -> Vec<usize> {
        let mut count: Vec<usize> =
            self.gates.iter().map(|g| g.input.iter().filter(|&&a| !mark[a]).count()).collect();
        let mut queue: Vec<usize> = (0..count.len()).filter(|&i| count[i] == 0).collect();
        let mut j = 0;
        while j < queue.len() {
            for &a in &self.gates[queue[j]].output {
                if !mark[a] {
                    mark[a] = true;
                    for &i in &self.uses[a] {
                        count[i] -= 1;
                        if count[i] == 0 {
                            queue.push(i);
                        }
                    }
                }
            }
            j += 1;
        }
        queue
    }

    /// Atom mask pinned by this source alone.
    pub fn generated(&self, term: Tm) -> Vec<bool> {
        let mut mark = vec![false; self.atoms.len()];
        self.words[&term].visit(&mut |a| mark[a] = true);
        self.fire(&mut mark);
        mark
    }

    /// Greedy basis of a closed set, for overlap keys.
    pub fn basis(&self, mask: &[bool]) -> Vec<Atom> {
        let mut prod = vec![false; mask.len()];
        for g in &self.gates {
            if g.input.iter().all(|&a| mask[a]) {
                for &a in &g.output {
                    assert!(mask[a]);
                    prod[a] = true;
                }
            }
        }
        let mut required: Vec<Atom> = (0..mask.len()).filter(|&a| mask[a] && !prod[a]).collect();
        let mut mark: Vec<bool> = (0..mask.len()).map(|a| mask[a] && !prod[a]).collect();
        self.fire(&mut mark);
        // Remaining cyclic dependencies. Break one at a time.
        for a in 0..mask.len() {
            if mask[a] && !mark[a] {
                required.push(a);
                mark[a] = true;
                self.fire(&mut mark);
            }
        }
        required
    }
}

/// Closure state with symbolic values (expressions in column variables).
pub(crate) struct Cone {
    pub col: Vec<Option<Tm>>,
    fired: Vec<bool>,
}

impl Cone {
    pub fn value(&self, net: &Network, term: Tm) -> Option<Tm> {
        net.words[&term].value(&self.col)
    }

    fn close(&mut self, net: &Network, checks: &mut Vec<Tm>) {
        let mut mark: Vec<_> = self.col.iter().map(Option::is_some).collect();
        for i in net.fire(&mut mark) {
            if !self.fired[i] {
                self.fired[i] = true;
                let g = &net.gates[i];
                let expr = g.op.clone().map(|p| p.value(&self.col).unwrap()).tm();
                g.out.bind(&mut self.col, expr, checks);
            }
        }
    }

    pub fn compute(net: &Network, terms: &[Tm], checks: &mut Vec<Tm>) -> Self {
        let mut s = Self { col: vec![None; net.atoms.len()], fired: vec![false; net.gates.len()] };
        for (i, &t) in terms.iter().enumerate() {
            net.words[&t].bind(&mut s.col, Tm::var(t.w(), i), checks);
        }
        s.close(net, checks);
        s
    }

    pub fn keys(&self, net: &Network, right: &Self) -> (Tm, Tm) {
        let mask: Vec<_> =
            self.col.iter().zip(&right.col).map(|(l, r)| l.is_some() && r.is_some()).collect();
        let basis = net.basis(&mask);
        let key = |cone: &Self| {
            Tm::pack(&basis.iter().map(|&a| cone.col[a].unwrap()).collect::<Vec<_>>())
        };
        (key(self), key(right))
    }

    pub fn join(&mut self, net: &Network, right: Self, offset: usize, checks: &mut Vec<Tm>) {
        let mut rename = Tm::subst_fn(|t| match t.node() {
            Node::Var(w, i) => Tm::var(w, offset + i),
            _ => unreachable!(),
        });
        for (l, r) in self.col.iter_mut().zip(right.col) {
            if l.is_none() {
                *l = r.map(&mut rename);
            }
        }
        for (l, r) in self.fired.iter_mut().zip(right.fired) {
            *l |= r;
        }
        self.close(net, checks);
    }
}
