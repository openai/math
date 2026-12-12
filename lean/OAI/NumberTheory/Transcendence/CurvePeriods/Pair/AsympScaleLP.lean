module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Pair.AsympSLPGenerate
public import OAI.NumberTheory.Transcendence.CurvePeriods.Pair.AsympSLPCertificate

/-!
# Scale inference tactic

A tactic for proving estimates with the asymptotics library (see Basic and
Additive for definitions). Similar usage to `price`, but does much more:
simultaneous reasoning about exact inequalities, multiplicative asymptotics,
additive asymptotics, cuts and separation of scales.

## User guide

Open `OAI.NumberTheory.Transcendence.CurvePeriods.Pair.Ultra`.

```lean
scale_lp [facts] scale [more_facts] unfold [defs]
```

All parts optional.

* Supply facts explicitly — it doesn't look for assumptions.
* `scale`: supply facts that *also* act as multipliers, important with
  symbolic exponents and coefficients.
* `unfold` to unfold some definitions/local lets for matching.
* See below for additional options such as `+full` and `+report`.

**Shapes** of goals and facts:

* Comparisons ≪, ≪≪, ≍, ≲, ≲≲, ≈.
* Cut.OK, comparisons between cuts.
* Large, Gap, Split.
* Events (`Ev`) with real, natural or integer comparisons (any of
  ≤ < ≥ > = ≠). Plain comparisons (not within `Ev`) also work.
* And, Or, Not, implication, Iff, True, False (also within `Ev`).

### Examples

```lean
open OAI.NumberTheory.Transcendence.CurvePeriods.Pair.Ultra
open Real

variable {x y z s t : Fam ℝ} {n : Fam ℕ} {c : ℝ}

-- Additive and multiplicative
example (hs : Large s)
    (hx : x ≈[little s] s/2) (hy : log y ≈[little s] 0) :
    y + s ≪≪[little s] exp x := by
  scale_lp [hs, hx, hy]

-- Scale separation, going to exact estimates
example (h : Gap s t)
    (hx : x ≪[power s] 1) :
    Ev (x^2 ≤ t) := by
  scale_lp [h, hx]

-- Floors and logs
example (hs : Large s)
    (hn : Ev (n = ⌊s⌋₊)) :
    log n ≈[little s] 0 := by
  scale_lp [hs, hn]

-- Symbolic exponent
example (hs : Large s) (hc : 1 < c) :
    s * (log s)^2 ≪≪[subpower s] s ^ c := by
  scale_lp [hs] scale [hc]

-- A symbolic denominator
example (hs : Large s) (hc : 0 < c)
    (hx : x ≲[little s] -s/c) :
    x ≲≲[little s] 0 := by
  scale_lp [hs, hx] scale [hc]
```

### Using scale hints

Supply **plain real** inequalities. A strict inequality gives a positive
multiplier, non-strict gives nonnegative. The multiplier is the difference,
e.g. `0 < c` gives c, `1 < c` gives c−1, `c ≤ d` gives d−c. The solver can
multiply linear relations by each of these (one layer, so if a product
would help too, supply it!).

Typical uses:

* Comparing powers such as x^c and x^d: give c < d, to multiply a lower
  bound on log x.
* Using an estimate about x to bound x^c: give the sign of c. This works
  best if the exponent is constant (not depending on Step). It can still
  be possible to use nonconstant exponents, especially in comparisons with
  some room.
* Clearing denominators in coefficients.

Rational coefficients shouldn't usually need any hints. Use fractions of
integers, not decimals.

### Tips

* Include **Large on scales**! You can also use Gap or Split. E.g. give
  `Large s` for growth comparisons in s (powers vs logs etc.) or when
  working with the cut `subpower s`.
* The tactic does sign reasoning. It also knows that constant nonzero
  quantities have log magnitude O(1); but make sure there is enough
  information to infer non-vanishing.
* Matching is mostly syntactic after β, η, ζ. Use standard notation for
  operations and types. Always write ℝ, ℕ, ℤ not aliases.
* Lemmas produced by tactics like `filter_upwards` may require wrapping,
  e.g. specifying the result with `show Ev ...`, for the right shape.
* For cuts, `base`, `little`, `big`, `subpower`, `power` are recognized.
  Abstract cuts also work but with fewer inferences.
* Recall the indexing convention (Basic). Avoid nested step scopes (having
  multiple Step instances in scope). A type ascription can block implicit
  lambda: write `↑n ≪[base] x`, not `(n : ℝ) ≪[base] x`.

### What the tactic knows about

For real terms:

* Polynomial expansion (limited for large expressions or powers)
  in the linear programming. Inverses are atoms with some cancellation
  (e.g. for handling rationals).
* Log magnitudes. Products, quotients, abs, neg, powers have good log
  rules. For real powers and sqrt give nonnegativity of the base if not
  clear.
* Also recognizes sums/differences, exp and log, max/min, real norm,
  casts from naturals and integers.
* E.g. doesn't inspect the inside of a sum over a finset; doesn't even
  infer nonnegativity of a norm of a complex number (supply as a fact if
  needed, e.g. `always (norm_nonneg z)`).

For naturals and integers:

* Converts comparisons to real. Recognizes common operations on natural and
  integer terms including `+`, `-`, `*`, natural powers, abs, max/min,
  floor/ceiling.
* This is not trying to be e.g. an integer linear arithmetic solver.
  And relations with casts can be limited: e.g. there are rules giving an
  equation like ↑(m+n) = ↑m + ↑n, good for linear and log reasoning,
  **not** cast normalization inside larger expressions.

### Failure, options

The tactic is a refutation engine (it takes the facts and the negation of the
goal and tries to show False). Not complete! Most of the reasoning is linear,
or log-linear. See implementation overview below.

Solver options go first:

```lean
scale_lp +report [facts]
scale_lp +full (steps := 500) [facts]
```

* `+report` for some diagnostics (when not just running out of budget).
  It gives approximate values assigned in the LP, which might help see
  what the solver missed. These are NOT counterexamples: e.g. a term
  x*y could be assigned a value independent of x and y; some constraints
  may not have been assigned or applied.
* Try `+full` for more complete log reasoning (can be expensive).
* There's a core and (if needed) a more expensive set of reasoning rules;
  use `-enhance` to only try the core.
* There are search budgets, adjustable with `steps`, `pivots`.
* Keep it simple and focus on the relevant facts. Especially with
  multipliers, don't add them unless they have work to do.
* If trying variants, use only the successful invocation in the final
  proof (unsuccessful search can take a while).

As with `price`:

* Assumes standard instances and interpretations throughout (including in
  implicit arguments). Uses direct proof generation as in other reflection
  tactics; like any proof the result simply has to type check in the kernel.
  Unsupported usages might give kernel type errors.
* Use with no unresolved metavariables and outside recursive definitions.

Intended for modest-size problems, e.g. a handful of facts at a time,
on terms with low polynomial complexity. Beware:

* expensive/exponential search (e.g. case splits about zeros/signs or
  sums/differences);
* expensive definitional equality checks (even a single term can be a
  problem if it could evaluate to an enormous number);
* CNF expansion;
* coefficients too large for the fixed margins used by the solver;
* terms large or deep (think of them as trees).

As usual large problems could e.g. strain stack or memory.

## Implementation overview

In a nutshell: Boolean + LP reasoning, on exact quantities, with
additional proxy quantities K(C), one per cut, to handle asymptotics.
K(C) is bigger than everything small for C, but negligible compared to
everything large. See SLP.Proxy for a precise justification, via a limit
over test sets.

Example LP rows:

* `C.OK x` gives x ≤ K(C).
* `¬ C.OK x` gives x > M K(C) (with M a fixed big number).
* Similar for comparing two cuts.
* And of course rows coming from exact comparisons.

Thus, as well as log reasoning like the `price` tactic, we can handle exact
arithmetic, additive estimates, and interaction between all three (e.g.
using log log magnitudes etc.). Comparing different growth regimes and
using strict estimates is straightforward.

* SLP.Compile does translation to clauses and prepares justifications.
  SLP.Generate does rule scheduling, using SLP.Principles.
* Core rules are mostly "syntactic": e.g. x+y is dominated by x
  or y (at base). Also some rules about scales, like growth of a
  scale dominating the log of the scale.
* Enhancement includes relating each term's classification at each
  recognized cut to a log comparison with the respective scale.
  Also relating exact comparison of terms with log comparison, on
  selected pairs (`+full`: on all pairs).
* SLP.Rows generates LP rows.
* SLP.Engine uses simplex and conflict-driven clause learning,
  returning a refutation trace on success.
* SLP.Certificate generates proofs. In particular, to certify
  LP conflicts we form positive combinations yielding zero. To
  prove the zero, we can use the Kronecker packing method of
  Arith.Scl.Pack in many cases. Otherwise use Grind's commutative
  ring normalizer.
-/

public meta section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Pair.Ultra.SLP

open Lean Meta

structure Options where
  /-- Use canonicalization to smooth differences such as implicit arguments. -/
  canon : Bool := true
  /-- Also try more expensive rules, if necessary. -/
  enhance : Bool := true
  /-- At enhancement, generate log-comparison links between *all* pairs. -/
  full : Bool := false
  /-- Solver step budget (decisions/conflicts) -/
  steps : Nat := 300
  /-- Simplex pivot budget -/
  pivots : Nat := 3000
  /-- Show some stats. -/
  stats : Bool := false
  /-- On failure with an LP model, show diagnostics. -/
  report : Bool := false

open Elab Tactic

declare_config_elab optionsElab Options

open OAI.NumberTheory.Transcendence.Arith.Scl

private def approx (q : Rat) : String :=
  if q.num.natAbs ≤ 100000 && q.den ≤ 100000 then toString q
  else
    let e : Int := ((q.num.natAbs.log2 : Int) - q.den.log2) * 301029995663981 / 1000000000000000 - 3
    let n := Int.tdiv (q.num * 10 ^ (-e).toNat) ((q.den : Int) * 10 ^ e.toNat)
    s!"~{n}e{e}"

private def score (v : Rows.Mon → Option Rat) : Rows.Poly → Option Rat
  | .num k => some k
  | .add k m p => do return k * (← v m) + (← score v p)

private def report (st : Rows.Store) (table : Simplex.Table) : Compile MessageData := do
  let raw (m : Rows.Mon) : Option Rat := do
    let idx ← st.monIds[m]?
    let r ← table.rows[idx]?
    return Rat.divInt r.value r.d
  let unit := (raw .unit).getD 1
  let val m := (raw m).map (· / unit)
  let estimate (x : Expr) : String :=
    let r := st.caching[PriceTac.body x]? |>.bind (fun p => score val p.pol.toPoly)
    (r.map approx).getD "?"
  let mut msg := m!"\nLP values for diagnosis (approximate; not a counterexample)"
  for c in (← get).cuts do
    if let some i := st.varIds[Rows.Variable.proxy (← key c)]? then
      if let some k := val (.ofVar i) then msg := msg ++ m!"\nK={approx k}: {c}"
  let header := msg ++ m!"\nvalue, log: term"
  withLocalDecl `i .instImplicit (mkConst ``Step) fun i => do
    let mut msg := header
    for x in (← get).terms do
      let e := (PriceTac.body x).instantiate1 i
      msg := msg ++ m!"\n{estimate x}, {estimate (logOf x)}: {e}"
    addMessageContext msg

private def attempt (opts : Options) : Compile (Except MessageData Expr) := do
  finish
  let store ← profileitM Exception "scale_lp rows" (← getOptions) Rows.generate
  let s ← get
  let problem : Engine.Problem := {
    size := s.atoms.size * 2
    vars := store.mons.size
    clauses := s.clauses.map (·.lits)
    rows := store.rows.map (·.row) }
  let (res, stats) ← profileitM Exception "scale_lp engine" (← getOptions) <|
    Engine.run problem ⟨opts.steps, opts.pivots⟩
  if opts.stats then
    logInfo m!"scale_lp: {s.terms.size} terms, {s.atoms.size} atoms, {s.clauses.size} clauses, \
      {problem.vars} LP vars, {problem.rows.size} gated rows; {repr stats}"
  match res with
  | .exhausted => return .error "out of solver budget"
  | .model t =>
    let msg := m!"no contradiction found"
    if opts.report then return .error (msg ++ (← report store t))
    return .error msg
  | .conflict cs i =>
    return .ok (← profileitM Exception "scale_lp cert" (← getOptions) <| Cert.conflict s store cs i)

private def solve (opts : Options) : Compile Expr := do
  generate
  let pre ← get
  match ← attempt {opts with report := opts.report && !opts.enhance} with
  | .ok e => return e
  | .error msg =>
    if !opts.enhance then throwError "scale_lp: {msg}"
    set pre
    enhance opts.full
    match ← attempt opts with
    | .ok e => return e
    | .error msg' =>
      throwError "scale_lp: {msg} (basic); enhanced: {msg'}"

private def prove (opts : Options) (target : Expr)
    (facts scales : Array Expr) : Compile Expr := do
  unless ← isProp target do throwError "scale_lp: expected proposition goal"
  let p ← preprocess target
  let finish : Compile Expr := do
    for f in facts do startFact f false
    for f in scales do startFact f true
    solve opts
  if p.isFalse then return ← finish
  withLocalDeclD `h (mkNot p) fun h => do
    compileProp true (mkNot p) h
    let proof ← finish
    return mkApp2 (mkConst ``Classical.byContradiction) p (← mkLambdaFVars #[h] proof)

private def config (ids : Array Ident) : TacticM Config := do
  let mut cfg : Config := {}
  for id in ids do
    match ← Term.resolveId? id (withInfo := true) with
    | some (.const n _) =>
      unless (← getConstInfo n).hasValue do throwErrorAt id "scale_lp: not a definition"
      cfg := {cfg with unfoldConsts := cfg.unfoldConsts.push n}
    | some (.fvar f) =>
      unless (← f.getValue?).isSome do throwErrorAt id "scale_lp: not a let"
      cfg := {cfg with unfoldLocals := cfg.unfoldLocals.push f}
    | _ => throwErrorAt id "scale_lp: not a constant or let"
  return cfg

def run (optsStx : Syntax) (facts scales : Array Term) (ids : Array Ident) : TacticM Unit :=
  closeMainGoalUsing `scale_lp fun target _ => do
    let opts ← optionsElab optsStx
    let cfg ← config ids
    let facts ← facts.mapM fun t => Term.withoutErrToSorry (elabTerm t none)
    let scales ← scales.mapM fun t => Term.withoutErrToSorry (elabTerm t none)
    withNewMCtxDepth do
      let target ← instantiateMVars target
      let facts ← facts.mapM instantiateMVars
      let scales ← scales.mapM instantiateMVars
      profileitM Exception "scale_lp front" (← getOptions) <|
        (prove opts target facts scales).run' {cfg := {cfg with useCanon := opts.canon}}

end OAI.NumberTheory.Transcendence.CurvePeriods.Pair.Ultra.SLP

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Pair.Ultra

open Lean Parser.Tactic

/-- Solve a scale inequality; see this file for usage. -/
scoped syntax (name := scaleLpTac)
  &"scale_lp" optConfig
  (colGt " [" term,* "]")?
  (colGt &" scale " "[" term,* "]")?
  (colGt " unfold " "[" ident,* "]")? : tactic

elab_rules : tactic
  | `(tactic| scale_lp $opts $[[$facts,*]]? $[scale [$scales,*]]? $[unfold [$ids,*]]?) =>
    SLP.run opts
      ((facts.map (·.getElems)).getD #[])
      ((scales.map (·.getElems)).getD #[])
      ((ids.map (·.getElems)).getD #[])

end OAI.NumberTheory.Transcendence.CurvePeriods.Pair.Ultra
