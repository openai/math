use super::*;

/// A symbolic proof response ending in a query.
/// Begin with [Problem::start], then apply any challenge rules and cite
/// any claims, yielding a [Query] to prove unsatisfiable.
#[derive(Clone, Debug)]
pub struct Builder<'a> {
    problem: &'a Problem,
    claim: &'a str,
    atoms: Vec<(&'a str, Atom)>,
    vars: Vec<Tm>,
    calls: Vec<Call>,
    pub(crate) facts: Vec<Vec<Produced>>,
    sources: Vec<Origin>,
    q: Query,
    flex: BTreeMap<usize, Flexible>,
    checked: std::collections::HashSet<Tm>,
}

/// Bookkeeping for certificate emission, in original fact order;
/// `g` is the fact's instantiated guard (before conjunction with input guard).
#[derive(Clone, Copy, Debug)]
pub(crate) enum Produced {
    Atom { g: Tm, atom: Atom, decreases: bool },
    Scalar { g: Tm, effect: Tm, rule: Option<usize> },
}

/// An atom available to invoke or cite (if guarded).
/// Opaque identity within builder.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Atom {
    id: usize,
    key: Tm,
    guard: Tm,
    decreases: bool,
}

impl Atom {
    pub fn key(self) -> Tm {
        self.key
    }
    pub fn guard(self) -> Tm {
        self.guard
    }
}

/// A challenge invocation.
#[derive(Clone, Debug)]
pub struct Call {
    pub rule: String,
    pub atom: Atom,
    pub play: Tm,
    pub witness: Tm,
    /// Produced atoms (fact order, skipping scalar facts).
    pub atoms: Vec<Atom>,
    /// Produced query rules (fact order; skipping atoms and unguarded facts).
    pub guarded: Vec<usize>,
}

/// Origin of a query rule.
#[derive(Clone, Debug)]
pub enum Origin {
    /// A fact supplied by a registered rule.
    Fact,
    /// Claim (atom, name, ix)
    Claim(Atom, String, Tm),
}

/// Omit conjunction with true (syntactic).
fn and(x: Tm, y: Tm) -> Tm {
    if x == Tm::bool(true) {
        y
    } else if y == Tm::bool(true) {
        x
    } else {
        x.and(y)
    }
}

impl Problem {
    pub fn start(&self, claim: &str) -> Builder<'_> {
        let c = self.claim(claim);
        let root =
            Atom { id: 0, key: self.schema.key(&c.pred), guard: Tm::bool(true), decreases: false };
        let q = Query { pos: vec![c.valid, c.guard, c.effect.not()], ..Query::default() };
        Builder {
            problem: self,
            claim: self.claims.get_key_value(claim).unwrap().0,
            atoms: vec![(&c.pred, root)],
            vars: vec![root.key, c.ix()],
            calls: vec![],
            facts: vec![],
            sources: vec![],
            q,
            flex: Default::default(),
            checked: Default::default(),
        }
    }
}

impl<'a> Builder<'a> {
    pub fn problem(&self) -> &'a Problem {
        self.problem
    }
    pub fn schema(&self) -> &'a Schema {
        &self.problem.schema
    }
    pub fn name(&self) -> &'a str {
        self.claim
    }
    pub fn claim(&self) -> &'a Claim {
        self.problem.claim(self.claim)
    }
    pub fn root(&self) -> Atom {
        self.atoms[0].1
    }
    pub fn key(&self) -> Tm {
        self.root().key
    }
    pub fn ix(&self) -> Tm {
        self.vars[1]
    }
    pub fn rank(&self) -> Tm {
        self.claim().rank
    }
    pub fn vars(&self) -> &[Tm] {
        &self.vars
    }
    pub fn pred(&self, atom: Atom) -> &'a str {
        let (pred, a) = self.atoms[atom.id];
        assert_eq!(a, atom);
        pred
    }

    /// Invoke challenge. Available if input guarded. Result witness variable
    /// always exists; facts guarded by input guard (and fact guards).
    pub fn call(&mut self, atom: Atom, rule: &str, play: Tm) -> Call {
        let r = self.schema().rule(rule);
        assert_eq!(r.pred, self.pred(atom));
        self.check_arg(play, r.play_w);

        let witness = Tm::var(r.wit_w, self.vars.len());
        self.vars.push(witness);
        let args = [atom.key, play, witness];
        let mut f = sub(&args);
        let mut atoms = vec![];
        let mut guarded = vec![];
        let mut facts = vec![];

        for Fact { guard, what } in &r.facts {
            let g = f(*guard);
            let guard = and(atom.guard, g);
            match what {
                What::Atom { pred, key, decreases } => {
                    let next = Atom {
                        id: self.atoms.len(),
                        key: f(*key),
                        guard,
                        decreases: *decreases && atom.id == 0,
                    };
                    atoms.push(next);
                    self.atoms.push((pred, next));
                    facts.push(Produced::Atom { g, atom: next, decreases: *decreases });
                }
                What::Scalar(t) => {
                    let effect = f(*t);
                    if guard == Tm::bool(true) {
                        self.q.pos.push(effect);
                        facts.push(Produced::Scalar { g, effect, rule: None });
                    } else {
                        facts.push(Produced::Scalar { g, effect, rule: Some(self.q.rules.len()) });
                        guarded.push(self.q.rules.len());
                        self.q.rules.push(crate::joins::Rule { guard, key: Tm::zero(0), effect });
                        self.sources.push(Origin::Fact);
                    }
                }
            }
        }
        let call = Call { rule: rule.into(), atom, play, witness, atoms, guarded };
        self.calls.push(call.clone());
        self.facts.push(facts);
        call
    }

    /// Invoke with empty play.
    pub fn project(&mut self, atom: Atom, rule: &str) -> Vec<Atom> {
        self.call(atom, rule, Tm::zero(0)).atoms
    }

    /// Cite a claim for its effect.
    /// Adds a query rule, with guard automatically including that the atom
    /// holds, that index is valid, claim guard true and rank sufficient.
    /// Returns rule index.
    pub fn cite(&mut self, atom: Atom, claim: &str, ix: Tm) -> usize {
        let c = self.problem.claim(claim);
        assert_eq!(c.pred, self.pred(atom));
        self.check_arg(ix, c.ix_w);

        let rule = self.citation(c, atom, self.rank(), ix);
        let i = self.q.rules.len();
        self.q.rules.push(rule);
        self.sources.push(Origin::Claim(atom, claim.into(), ix));
        i
    }

    pub fn calls(&self) -> &[Call] {
        &self.calls
    }
    pub fn query(&self) -> &Query {
        &self.q
    }
    /// Rules in order added by call and cite.
    pub fn origins(&self) -> &[Origin] {
        &self.sources
    }

    pub fn config(&mut self) -> &mut Config {
        &mut self.q.cfg
    }
    pub fn hint(&mut self, hint: Hint) {
        self.config().hints.push(hint);
    }
    pub fn scan(&mut self, t: Tm) {
        self.hint(Hint::Scan(t));
    }
    pub fn activate(&mut self, i: usize) {
        self.hint(Hint::Activate(i));
    }
}

impl Builder<'_> {
    pub(crate) fn weak(&self, c: &Claim, a: Atom) -> bool {
        c.priority < self.claim().priority || (c.priority == self.claim().priority && a.decreases)
    }
    // Common formula of citation hypotheses.
    fn citation(&self, c: &Claim, a: Atom, rank: Tm, ix: Tm) -> crate::joins::Rule {
        let args = [a.key, ix];
        let mut f = sub(&args);
        let weak = self.weak(c, a);
        let lower = if weak { rank.ult(f(c.rank)).not() } else { f(c.rank).ult(rank) };
        let guard = a.guard.and(lower.and(f(c.valid).and(f(c.guard))));
        crate::joins::Rule { guard, key: ix, effect: f(c.effect) }
    }

    fn check_arg(&mut self, t: Tm, w: usize) {
        assert_eq!(t.w(), w);
        let mut stack = vec![t];
        while let Some(x) = stack.pop() {
            if !self.checked.insert(x) {
                continue;
            }
            match x.node() {
                Node::Var(_, i) => assert_eq!(self.vars[i], x),
                n => {
                    n.map(|y| stack.push(y));
                }
            }
        }
    }
}
// A citation that can be instantiated again at a different index.
// Optionally projected via a rule with a single atom fact.
#[derive(Clone, Debug)]
struct Flexible {
    atom: Atom,
    claim: String,
    project: Option<(String, Tm)>, // rule and play in atom key and index
}

impl Flexible {
    fn apply(&self, b: &mut Builder, ix: Tm) -> usize {
        let mut a = self.atom;
        if let Some((r, play)) = &self.project {
            let p = sub(&[a.key, ix])(*play);
            a = b.call(a, r, p).atoms[0];
        }
        b.cite(a, &self.claim, ix)
    }

    // Template: instantiated query hypothesis as function of index;
    // exactly this scalar will result from apply().
    fn hint(&self, b: &Builder, choose: Tm) -> Option<crate::joins::Dynamic> {
        let c = b.problem.claim(&self.claim);
        let inputs = vec![self.atom.key, self.atom.guard, b.rank()];
        let mut a = self.atom;
        a.key = Tm::var(inputs[0].w(), 0);
        if a.guard != Tm::bool(true) {
            a.guard = Tm::var(1, 1);
        }
        let rank = Tm::var(inputs[2].w(), 2);
        let ix = Tm::var(c.ix_w, 3);

        if let Some((rule, play)) = &self.project {
            let r = b.schema().rule(rule);
            let [Fact { guard, what: What::Atom { key, decreases, .. } }] = r.facts.as_slice()
            else {
                return None;
            };
            // Require independence of call witness and stable syntax of guard.
            let w = Tm::var(r.wit_w, 2);
            if key.vars().contains(&w) || guard.vars().contains(&w) {
                return None;
            }
            if matches!(guard.node(), Node::Var(..)) {
                return None;
            }

            let p = sub(&[a.key, ix])(*play);
            let args = [a.key, p];
            a.guard = and(a.guard, sub(&args)(*guard));
            a.key = sub(&args)(*key);
            a.decreases = *decreases && a.id == 0;
        }
        Some(crate::joins::Dynamic { inputs, choose, test: b.citation(c, a, rank, ix).hyp() })
    }
}

impl Builder<'_> {
    /// Like cite, with index term in the atom key (var 0); marks as a
    /// dynamic rule. Planner will treat it as an opaque negative filter
    /// requiring atom key, atom guard, and claim rank pinned. During proof
    /// it can save work by introducing new citations at new index terms
    /// (e.g., supplied data per row, avoiding re-computation of the term).
    pub fn cite_dynamic(&mut self, atom: Atom, claim: &str, choose: Tm) -> usize {
        self.flexible(atom, claim, choose, None)
    }

    pub(crate) fn flexible(
        &mut self,
        atom: Atom,
        claim: &str,
        choose: Tm,
        project: Option<(String, Tm)>,
    ) -> usize {
        let f = Flexible { atom, claim: claim.into(), project };
        let i = f.apply(self, sub(&[atom.key, atom.guard, self.rank()])(choose));
        if let Some(d) = f.hint(self, choose) {
            self.flex.insert(i, f);
            self.q.cfg.dynamic.insert(i, d);
        }
        i
    }

    /// Incorporate new citations after dynamic proof. Thus theorem
    /// hypotheses correspond to hypotheses of the extended builder.
    pub fn extend(&mut self, choices: crate::joins::Choices) {
        for (i, ix) in choices {
            self.flex[&i].clone().apply(self, ix);
        }
    }
}
