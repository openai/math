use super::*;

enum Cert<'a> {
    Simple(Box<dyn Fn(&Builder) -> crate::relational_algebra::Thm + 'a>),
    Dynamic(Box<dyn Fn(&Builder) -> (crate::relational_algebra::Thm, crate::joins::Choices) + 'a>),
}
type Build<'a> = Box<dyn Fn(&mut Session) + 'a>;
type Hook<'a> = Box<dyn Fn(&mut Session, Atom) + 'a>;
type Custom<'a> = Box<dyn Fn(&Pack, &BatchId, &Column) -> Vec<(String, Column)> + 'a>;

/// Claims with handlers for (a) deriving the proof query, and optionally
/// (b) custom backward demand, for heavy solver internals.
///
/// Registration adds claims and hooks. For retrograde slicing, the user
/// runs registration a second time to build a compact Pack adapted to a
/// previous demand [slice](BackwardPass).
pub struct Pack<'a> {
    problem: Problem,
    prev: Option<&'a Demand>,
    builders: BTreeMap<String, Build<'a>>,
    hooks: BTreeMap<String, BTreeMap<String, Vec<Hook<'a>>>>,
    tweaks: Vec<Build<'a>>,
    pub(crate) custom: BTreeMap<String, Custom<'a>>,
    certs: BTreeMap<String, Cert<'a>>,

    /// Filter preference per cited claim, lower first; default ix_w.
    pub weight: BTreeMap<String, i32>,
    pub(crate) ledgers: ledger::State<'a>,
    pub(crate) memos: BTreeMap<String, memo::Entry>,
    postseal: Vec<Box<dyn FnOnce(&mut Pack) + 'a>>,
}

/// A claim proof building session. Derefs to [Builder].
pub struct Session<'a> {
    b: Builder<'a>,
    pack: &'a Pack<'a>,
}

impl<'a> std::ops::Deref for Session<'a> {
    type Target = Builder<'a>;
    fn deref(&self) -> &Self::Target {
        &self.b
    }
}
impl std::ops::DerefMut for Session<'_> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.b
    }
}

impl<'a> Session<'a> {
    pub fn pack(&self) -> &'a Pack<'a> {
        self.pack
    }

    /// Invoke hooks for atom predicate, "" (default) group.
    ///
    /// Execution immediate, no memoization. To invoke the default hooks on
    /// additional atoms produced by calls, it is the caller's responsibility
    /// to invoke explicitly, e.g. `s.invoke_all(call.atoms)`.
    pub fn invoke(&mut self, a: Atom) {
        self.invoke_at(a, "");
    }

    pub fn invoke_all(&mut self, atoms: impl IntoIterator<Item = Atom>) {
        for a in atoms {
            self.invoke(a)
        }
    }

    /// Invoke hooks for this group only.
    pub fn invoke_at(&mut self, a: Atom, group: &str) {
        if let Some(hs) = self.pack.hooks.get(self.pred(a)).and_then(|m| m.get(group)) {
            for h in hs {
                h(self, a);
            }
        }
    }

    // wrappers to allow two-phase-borrow notation=s.cite(s.root(), ...)
    pub fn cite(&mut self, a: Atom, claim: &str, ix: Tm) -> usize {
        self.b.cite(a, claim, ix)
    }
    pub fn cite_dynamic(&mut self, a: Atom, claim: &str, choose: Tm) -> usize {
        self.b.cite_dynamic(a, claim, choose)
    }
    pub fn call(&mut self, a: Atom, rule: &str, play: Tm) -> Call {
        self.b.call(a, rule, play)
    }
    pub fn project(&mut self, a: Atom, rule: &str) -> Vec<Atom> {
        self.b.project(a, rule)
    }
    pub fn hint(&mut self, hint: Hint) {
        self.b.hint(hint);
    }
    pub fn scan(&mut self, t: Tm) {
        self.b.scan(t);
    }
    pub fn activate(&mut self, i: usize) {
        self.b.activate(i);
    }
}

impl<'a> Pack<'a> {
    pub fn new(schema: Schema, rank_w: usize, prev: Option<&'a Demand>) -> Self {
        Pack {
            problem: Problem::new(schema, rank_w),
            prev,
            builders: BTreeMap::new(),
            hooks: BTreeMap::new(),
            tweaks: vec![],
            custom: BTreeMap::new(),
            certs: BTreeMap::new(),
            ledgers: Default::default(),
            weight: BTreeMap::new(),
            memos: Default::default(),
            postseal: vec![],
        }
    }
    /// Final registration callbacks. Run at end of seal(), in order.
    /// Don't register more postseal callbacks, ledgers or memos here;
    /// beware memo builders can run before this.
    pub fn postseal(&mut self, f: impl FnOnce(&mut Pack) + 'a) {
        self.postseal.push(Box::new(f));
    }

    pub(crate) fn finish_postseal(&mut self) {
        for f in std::mem::take(&mut self.postseal) {
            f(self);
        }
        assert!(self.postseal.is_empty());
    }

    pub fn problem(&self) -> &Problem {
        &self.problem
    }
    pub fn schema(&self) -> &Schema {
        &self.problem.schema
    }
    pub fn rank_w(&self) -> usize {
        self.problem.rank_w
    }
    pub fn prev(&self) -> Option<&'a Demand> {
        self.prev
    }

    /// Register a claim and the callback building its proof (response).
    pub fn add(&mut self, name: &str, claim: Claim, build: impl Fn(&mut Session) + 'a) {
        self.problem.add(name, claim);
        self.builders.insert(name.into(), Box::new(build));
    }

    /// Register a hook, default group. Typically projection and/or citation.
    /// Multiple hooks per predicate are all invoked (in registration order).
    pub fn on(&mut self, pred: &str, hook: impl Fn(&mut Session, Atom) + 'a) {
        self.on_group(pred, "", hook)
    }
    pub fn on_group(&mut self, pred: &str, group: &str, hook: impl Fn(&mut Session, Atom) + 'a) {
        self.schema().w(pred); // validate
        self.hooks
            .entry(pred.into())
            .or_default()
            .entry(group.into())
            .or_default()
            .push(Box::new(hook));
    }

    /// Add hook invoking a rule with empty play and invoking default hooks
    /// on its output atoms.
    pub fn project(&mut self, rule: &str) {
        let pred = self.schema().rule(rule).pred.clone();
        let rule = rule.to_string();
        self.on(&pred, move |s, a| {
            let atoms = s.project(a, &rule);
            s.invoke_all(atoms);
        });
    }

    /// Generic customization opportunity at end of building each proof.
    pub fn tweak(&mut self, cb: impl Fn(&mut Session) + 'a) {
        self.tweaks.push(Box::new(cb));
    }

    /// Override automatic planner-based retrograde for a claim.
    /// Given demanded tokens for this claim (one BatchId), return tokens to
    /// additionally demand to justify them. These are filtered to valid tokens
    /// of rank+priority <= current.
    pub fn custom(
        &mut self,
        name: &str,
        cb: impl Fn(&Pack, &BatchId, &Column) -> Vec<(String, Column)> + 'a,
    ) {
        assert!(self.custom.insert(name.into(), Box::new(cb)).is_none());
    }

    /// Generate a proof query. Must be UNSAT on all demanded tokens if
    /// using automatic retrograde. Final compact pack: must be UNSAT globally.
    pub fn build(&self, name: &str) -> Builder<'_> {
        let mut s = Session { b: self.problem.start(name), pack: self };
        self.builders[name](&mut s);
        let weights: Vec<_> = s
            .origins()
            .iter()
            .map(|o| match o {
                Origin::Fact => i32::MIN,
                Origin::Claim(_, n, _) => self
                    .weight
                    .get(n)
                    .copied()
                    .unwrap_or_else(|| self.problem.claim(n).ix_w.try_into().unwrap()),
            })
            .collect();
        for (i, w) in weights.into_iter().enumerate() {
            s.config().order.entry(i).or_insert(w);
        }
        for f in &self.tweaks {
            f(&mut s);
        }
        s.b
    }
}

impl<'a> Pack<'a> {
    /// Replacement for the default proof planner. Must return proof of
    /// query (hypotheses subset OK).
    pub fn certify_with(
        &mut self,
        name: &str,
        cert: impl Fn(&Builder) -> crate::relational_algebra::Thm + 'a,
    ) {
        assert!(self.certs.insert(name.into(), Cert::Simple(Box::new(cert))).is_none());
    }

    /// As certify_with but allowing extra citations from dynamic rules.
    pub fn certify_with_dynamic(
        &mut self,
        name: &str,
        cert: impl Fn(&Builder) -> (crate::relational_algebra::Thm, crate::joins::Choices) + 'a,
    ) {
        assert!(self.certs.insert(name.into(), Cert::Dynamic(Box::new(cert))).is_none());
    }

    /// Prove the claim query, possibly after extending the builder with
    /// new citations. Theorem hypotheses a subset.
    pub fn close(
        &self,
        b: &mut Builder,
    ) -> Result<crate::relational_algebra::Thm, crate::joins::Error> {
        let (h, choices) = match self.certs.get(b.name()) {
            Some(Cert::Simple(f)) => return Ok(f(b)),
            Some(Cert::Dynamic(f)) => f(b),
            None => b.query().prove_dynamic()?,
        };
        b.extend(choices);
        Ok(h)
    }
}
