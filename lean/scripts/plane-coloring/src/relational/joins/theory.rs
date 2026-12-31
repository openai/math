//! Saturate equations for a branch and build a cone network.
//!
//! Start with the RA e-graph (congruence, literals, some boolean reasoning).
//! Treat each concatenation as a seam on its output class. Likewise for
//! extracts via a split/reassembly lemma. Establish that projecting either
//! side of a seam does recover that piece. This handles aligned seams by
//! congruence. At misaligned seams, propagate smaller seams by associativity.
//! New equations can trigger further e-graph propagation, and so on.
//!
//! Finally describe each word of interest (including inputs and output of
//! each gate) as a pack of undivided atoms and literals. We count on the
//! saturation implemented here to make overlapping information line up,
//! but the certificate direction only uses that the words really do equal
//! their packs, and that the child projections recover the pieces.

use crate::joins::cone::{Kind, Network, Pack};
use crate::relational_algebra::{DHashMap, Node, Proof, Tm};
use std::rc::Rc;

pub(crate) struct World {
    pub net: Network,
    pub vars: Vec<Tm>,
    /// Explicit unsigned `< n` bounds we can use as sources.
    pub bounds: Vec<(Tm, usize)>,
}

/// Additional term facts for e-graph proof.
#[derive(Default)]
pub(crate) struct Log(Vec<Action>);

impl Log {
    // For proof generation.
    pub fn replay(&self, p: &mut Proof) {
        for &a in &self.0 {
            a.run(p);
        }
    }
}

#[derive(Clone, Copy)]
enum Action {
    Touch(Tm),
    Project(Cut),
    Assoc(Tm, Tm, Tm),
    Empty(Tm),
    Full(Tm),
    Split(Tm, usize),
    Split3(Tm, usize, usize),
    Out(Tm, usize, usize),
}

impl Action {
    fn run(self, p: &mut Proof) {
        match self {
            Self::Touch(t) => {
                p.root(t);
            }
            Self::Project(Cut(h, l)) => p.project(h, l),
            Self::Assoc(h, m, l) => p.assoc(h, m, l),
            Self::Empty(x) => p.empty_app(x),
            Self::Full(x) => p.extract_full(x),
            Self::Split(x, k) => p.split(x, k),
            Self::Split3(x, s, l) => p.split3(x, s, l),
            Self::Out(x, s, l) => p.extract_oob(x, s, l),
        }
    }
}

#[derive(Clone, Copy)]
struct Cut(Tm, Tm); // hi, lo

impl Cut {
    fn word(self) -> Tm {
        self.0.app(self.1)
    }
    fn low(self) -> usize {
        self.1.w()
    }
}

#[derive(Default)]
struct Engine {
    p: Proof,
    log: Log,

    /// Seams processed per root (may be stale after unprocessed merges).
    /// First is used as defining seam.
    seams: DHashMap<Tm, Vec<Cut>>,
    todo: Vec<Cut>,
}

pub(crate) fn build(roots: &[Tm], hyps: &[Tm]) -> (Log, Option<World>) {
    let terms = Tm::postorder(roots.iter().chain(hyps).copied());
    build_terms(&terms, hyps, &Default::default())
}

/// Like build, with postorder supplied (including hypothesis terms).
/// May stop at marked opaque terms. These are not opaque to the e-graph;
/// just suppressing cone dependencies not wanted by a factor script.
pub(crate) fn build_terms(
    terms: &[Tm],
    hyps: &[Tm],
    opaque: &crate::relational_algebra::DHashSet<Tm>,
) -> (Log, Option<World>) {
    let mut eng = engine(Proof::new(hyps), terms, opaque);
    let world = (!eng.p.contradiction()).then(|| eng.readout(terms, opaque));
    (eng.log, world)
}

/// Add seam (bit-vector concatenation / extraction) reasoning to the
/// proof. Supply a term forest; cuts are collected only from here (so
/// normally include both hypotheses and goals). Does not add hypotheses.
/// If it panics the proof should be discarded.
pub fn saturate(p: &mut Proof, roots: &[Tm]) {
    let terms = Tm::postorder(roots.iter().copied());
    *p = engine(std::mem::take(p), &terms, &Default::default()).p;
}

fn engine(p: Proof, terms: &[Tm], opaque: &crate::relational_algebra::DHashSet<Tm>) -> Engine {
    let mut eng = Engine { p, ..Engine::default() };
    for &term in terms {
        eng.act(Action::Touch(term));
        if opaque.contains(&term) {
            continue;
        }
        match term.node() {
            Node::App(h, l) => eng.cut(h, l),
            Node::Extract(s, l, x) => eng.extract(x, s, l),
            _ => (),
        }
    }
    eng.run();
    eng
}

impl Engine {
    fn act(&mut self, a: Action) {
        a.run(&mut self.p);
        self.log.0.push(a);
    }

    fn cut(&mut self, h: Tm, l: Tm) {
        if l.w() == 0 {
            self.act(Action::Empty(h));
        } else if h.w() == 0 {
            self.act(Action::Empty(l));
        } else {
            let c = Cut(h, l);
            self.act(Action::Project(c));
            self.todo.push(c);
        }
    }

    fn split(&mut self, x: Tm, low: usize) -> Cut {
        self.act(Action::Split(x, low));
        let h = x.extract(low, x.w() - low);
        let l = x.extract(0, low);
        self.cut(h, l);
        Cut(h, l)
    }

    fn extract(&mut self, x: Tm, s: usize, len: usize) {
        if len == 0 {
            return;
        }
        let w = x.w();
        if s >= w {
            self.act(Action::Out(x, s, len));
        } else if len > w - s {
            self.act(Action::Out(x, s, len));
            self.extract(x, s, w - s);
            self.cut(Tm::zero(len - (w - s)), x.extract(s, w - s));
        } else if len == w {
            self.act(Action::Full(x));
        } else if s == 0 {
            self.split(x, len);
        } else if s + len == w {
            self.split(x, s);
        } else {
            self.act(Action::Split3(x, s, len));
            let l = x.extract(0, s);
            let m = x.extract(s, len);
            let h = x.extract(s + len, w - (s + len));
            self.cut(m, l);
            self.cut(h, m.app(l));
        }
    }

    fn run(&mut self) {
        let mut cursor = self.p.merges().len();
        loop {
            if self.p.contradiction() {
                break;
            }

            // Replay seams of a merged-away root.
            while let Some(&(loser, _)) = self.p.merges().get(cursor) {
                if let Some(v) = self.seams.remove(&loser) {
                    self.todo.extend(v.into_iter().rev());
                }
                cursor += 1;
            }

            let Some(c) = self.todo.pop() else {
                break;
            };
            let w = self.p.root(c.word());
            let v = self.seams.entry(w).or_default();
            if v.iter().any(|d| d.low() == c.low()) {
                continue; // both children equal by congruence of projections
            }
            v.push(c);
            if v.len() > 1 {
                // Compare with defining seam. The misalignment is resolved
                // by creating seams strictly smaller (in narrower words).
                let d = v[0];
                let (wide, narrow) = if c.low() > d.low() { (c, d) } else { (d, c) };

                // h ++ wideLow = narrowHigh ++ narrowLow.
                // Split wideLow = m ++ l; regroup to (h ++ m) ++ l.
                // This induces narrowHigh = h ++ m by projection.
                let Cut(h, wide_low) = wide;
                let Cut(m, l) = self.split(wide_low, narrow.low());
                self.act(Action::Assoc(h, m, l));
                self.act(Action::Project(Cut(h.app(m), l)));
                self.cut(h, m);
            }
        }
    }

    fn readout(&mut self, terms: &[Tm], opaque: &crate::relational_algebra::DHashSet<Tm>) -> World {
        let mark = self.p.merges().len();
        let mut words = DHashMap::default();
        let mut atoms = vec![];
        for &t in terms {
            self.pack(&mut words, &mut atoms, t);
        }
        let mut net = Network::new(atoms, words);
        let mut vars = vec![];
        let mut bounds = vec![];
        for &t in terms {
            if opaque.contains(&t) {
                continue;
            }
            match t.node() {
                Node::Var(..) => vars.push(t),
                Node::Ult(a, b) if self.p.literal(t) == Some(Tm::bool(true)) => {
                    if let Some(Node::Lit(v)) = self.p.literal(b).map(Tm::node)
                        && let Some(n) = v.as_usize()
                    {
                        bounds.push((a, n));
                    }
                }
                _ => {}
            }
            if self.keep_gate(t) {
                net.add_gate(t);
            }
        }
        assert!(!self.p.contradiction());
        assert_eq!(mark, self.p.merges().len());
        World { net, vars, bounds }
    }

    fn pack(&mut self, words: &mut DHashMap<Tm, Pack>, atoms: &mut Vec<Tm>, t: Tm) -> Pack {
        let root = self.p.root(t);
        let pack = if let Some(p) = words.get(&root) {
            p.clone()
        } else {
            let kind = if let Some(k) = self.p.literal(t) {
                Kind::Const(k)
            } else if let Some(v) = self.seams.get(&root) {
                let Cut(h, l) = v[0];
                Kind::Cat(Rc::new((self.pack(words, atoms, h), self.pack(words, atoms, l))))
            } else {
                let i = atoms.len();
                atoms.push(root);
                Kind::Atom(i)
            };
            let p = Pack { w: t.w(), kind };
            words.insert(root, p.clone());
            p
        };
        words.insert(t, pack.clone());
        pack
    }

    /// Skip gates whose constraint is automatically satisfied due to
    /// structural bit pieces, congruence propagation or literals.
    fn keep_gate(&mut self, t: Tm) -> bool {
        if t.w() == 0 {
            return false;
        }
        let node = t.node();
        match node {
            Node::Var(..) | Node::Lit(_) | Node::App(..) | Node::Extract(..) => false,
            Node::Row(..) | Node::Rank(..) | Node::Call(..) => true,
            Node::Eq(x, y) if self.p.root(x) == self.p.root(y) => false,
            Node::Mux(c, ..) if self.p.literal(c).is_some() => false,
            Node::And(x, y) | Node::Or(x, y) if t.w() == 1 => {
                self.p.literal(x).is_none() && self.p.literal(y).is_none()
            }
            _ => node.try_map(|x| self.p.literal(x).ok_or(())).is_err(),
        }
    }
}
