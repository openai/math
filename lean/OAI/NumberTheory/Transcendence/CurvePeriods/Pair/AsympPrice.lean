module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Pair.AsympSolver
public meta import Lean.Elab.Tactic.ElabTerm

/-!
# Automatic price comparisons

## User guide

With the implicit-step indexing convention of Basic, `price` handles many
size arguments in one line.

```lean
price [h₁, h₂, ...] scale [ha, hb, ...] unfold [d₁, d₂, ...]
```

All three parts optional. Also, append `report` to see diagnostics if no proof is found.

* Supply facts explicitly in the first list; e.g. a hypothesis of type
  `x ≪[C] y`, `x ≪≪[C] y`, `x ≍[C] y`, `Large x`, `Gap x y`, `C ≤ D`, or
  `Ev (x ≤ y)` on reals (also <, =, or ≠ 0).
* For symbolic exponents, supply signs/margins by `scale` (more below).
* `unfold` is delta expansion as preprocessing, e.g. to request unfolding
  of some local lets and definitions. Otherwise matching is mostly syntactic
  (modulo β/η/ζ and some differences in implicit arguments). Write reals
  as ℝ and operations in the standard notation `x + y`, `x * y`, etc.
* Goals: price comparisons, `Large`, eventual inequalities, `False`.
  To conclude an eventual inequality, aim to have strict room at the level
  of big-O comparisons! It's not meant for exact inequalities.
* Also accepts, as facts, `∧` of inputs, negated comparisons,
  and plain real inequalities (lifted to constant sequences).

Example:

```lean
open OAI.NumberTheory.Transcendence.CurvePeriods.Pair.Ultra

example (N L x : Fam ℝ) (h : Gap L N) (hx : x ≪[subpower L] N) :
    x^2 + N ≪≪[subpower L] L * N^2 := by
  price [h, hx]
```

`Gap L N` supplies that both are large and that `power L ≤ subpower N`
(think e.g. L = log N).

### What price is trying

Given also the negation of the goal, we try to get a contradiction.
This is a small forward reasoning engine feeding an LP solver on log magnitudes.
Not complete. Some details and tips:

* Two key facts used internally to unlock inferences about terms:
  NN (eventually nonnegative) and NZ (eventually nonzero).
  E.g. `x ≪[C] y` gives a log row if x is NZ. We also derive that y is NZ then.
* `Ev (x ≤ y)` is useful if x is NN (make sure there's information available
  to infer that). For instance, with v in a normed space and
  `h : Ev (‖v‖ ≤ t)`, to get `‖v‖ ≪[base] t` write
  `price [h, always (norm_nonneg v)]`.
* Some sign inferences about elementary operations are automatic:
  NN on `|x|` and on natural casts; NZ on a product propagates to both factors;
  etc. See Rules for the operations and implications.
* At addition/subtraction we can branch to a price upper bound in terms
  of one of the two inputs. (This rule can be skipped for a sum/difference
  of constants.) We don't try to move summands to the other side.
* LP uses known inclusions between cuts (including base least and
  `subpower x ≤ power x`).

### Powers and multipliers

We generate log identities for natural powers (unconditional) and
real powers (when the base has NN). If the exponent has the form a/b
and b has NZ, another row is generated with the denominator cleared;
prefer writing it in this form. In particular use explicit fractions
for rationals, e.g. `(-1/2 : ℝ)`, not `(-0.5 : ℝ)`.

These identities can have symbolic coefficients. For instance with
natural d and u = v^d we have log u = d * log v. LP treats each monomial
as a separate variable. For the monomials LP uses the ring operations
`+, -, *` and numerals (division a/b is an atom; a natural cast is
an atom except on numerals).

Use `scale` to supply multipliers (positive or nonnegative scalars):
each input is a real inequality `a < b` or `a ≤ b`, supplying b - a.
This gives the LP extra rows, multiplying each row by each multiplier.
These inequalities are also fed into the usual sign propagation.

Example:

```lean
example (N x : Fam ℝ) (hx : x ≪[base] N) (h : Large N)
    (a : ℝ) (ha : 1 < a) :
    Ev (|x| < N^a) := by
  price [hx, h] scale [ha]
```

Here `scale [ha]` allows the LP to use (a - 1) log N as strictly positive
at the base cut (and indeed at `subpower N`).

Sometimes one may have to provide e.g. d and d * d as multipliers
if doing several exponent arithmetic steps in one go.

### Limitations on usage

This tactic is designed for use in our pair counting proofs.

* Assumes the operations and relations it encounters use the usual instances
  (no custom addition or absolute value on reals etc). Like other reflection
  tactics it relies directly on kernel type checking of the resulting proof;
  unsupported inputs might give a kernel type error.
* Use with no unresolved metavariables, and outside recursive definitions.
* Use modest-size polynomials. Also, the tactic may case-split at additions,
  max, etc.; keep the resulting number of branches manageable.
* As elsewhere, be aware of elaboration with the implicit step. E.g. write
  `↑x ≪[base] 1`, not `(x : ℝ) ≪[base] 1` (a type ascription can block
  the implicit lambda); avoid using nested step scopes.

## Implementation

The front-end here does forward reasoning from hypotheses and negated goal,
including reasoning about nonvanishing. This feeds facts to the LP solver.
The rules the front-end uses are proved in Rules. We give it only the facts
supplied by the user and the rules instantiated on the finite set of relevant
terms.
-/

meta section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Pair.Ultra.PriceTac

open Lean Meta
open PriceProof

/-! ## State for forward chaining -/

structure Claim where
  prop : Expr
  proof : Expr
  deriving Inhabited

structure Branch where
  a : Expr
  b : Expr
  proof : Expr

structure Config where
  constants : Array Name := #[]
  locals : Array FVarId := #[]
  diagnostics : Bool := false

structure State where
  config : Config
  -- Processing queue. Each formula is added at most once on a path through the search tree.
  queue : Std.Queue Claim := ∅
  seen : Std.HashSet Expr := ∅
  -- Quantity terms (families of reals) that we've seen
  terms : Array Expr := #[]
  registered : Std.HashSet Expr := ∅
  -- Known signs: the only antecedents we use. Also, rules waiting for such facts.
  known : Std.HashMap Expr Expr := ∅
  waiting : Std.HashMap Expr (List Claim) := ∅
  -- LP facts
  lp : LP.State := {}
  -- Branches remaining
  branches : Std.Queue Branch := ∅
  -- Cache for beta/eta/zeta normalization
  cache : Std.HashMap Expr Expr := ∅

abbrev M := StateRefT State MetaM

def lp {α : Type} (x : LP.M α) : M α := do
  let init ← modifyGet fun s => (s.lp, { s with lp := {} })
  let (a, st) ← x.run init
  modify fun s => { s with lp := st }
  return a

/-- Syntactic normalization with a cache shared across rule instances. -/
partial def normalize (e : Expr) : M Expr := do
  if let some v := (← get).cache[e]? then return v
  Core.checkSystem "price normalize"
  let v ← withIncRecDepth do
    match e with
    | .app f a =>
      let f ← normalize f
      let a ← normalize a
      if f.isLambda then normalize (f.bindingBody!.instantiate1 a)
      else return e.updateApp! f a
    | .mdata _ b => normalize b
    | .letE _ _ a b _ => normalize (b.instantiate1 (← normalize a))
    | .lam _ d b _ =>
      return (e.updateLambdaE! (← normalize d) (← normalize b)).eta
    | .forallE _ d b _ =>
      return e.updateForallE! (← normalize d) (← normalize b)
    | .proj _ _ b => return e.updateProj! (← normalize b)
    | _ => pure e
  modify fun s => { s with cache := s.cache.insert e v }
  return v

def preprocess (e : Expr) : M Expr := do
  let cfg := (← get).config
  let mut e := e
  unless cfg.locals.isEmpty do
    e ← zetaDeltaFVars e cfg.locals
  unless cfg.constants.isEmpty do
    e ← deltaExpand e cfg.constants.contains
  if e.hasMVar then
    throwError "price: metavariables in {e}"
  normalize e

def emit (prop proof : Expr) : M Unit := do
  unless (← get).seen.contains prop do
    modify fun s => { s with seen := s.seen.insert prop,
                             queue := s.queue.enqueue ⟨prop, proof⟩ }

/-- Apply one of the theorems from Rules. -/
def rule (name : Name) (args : Array Expr) : M Unit := do
  let mut type := (← getConstInfo name).type
  for _ in args do
    type := type.bindingBody!
  emit (← normalize (type.instantiateRev args)) (mkAppN (mkConst name) args)

/-! ## Rule instantiation on quantities -/

/-- Generate facts (or implications) about a term and relevant subterms,
once on each path. Input has type Fam ℝ and is normalized. We expect
the usual operations/notation from these files (no custom instances). -/
partial def register (term : Expr) : M Unit := withIncRecDepth do
  if (← get).registered.contains term then return
  modify fun s => { s with registered := s.registered.insert term, terms := s.terms.push term }
  let e := body term
  let static := !e.hasLooseBVars
  if static then rule ``constRule #[e]
  if let some n := e.nat? then
    if n == 0 then rule ``zeroRule #[]
    else if n == 1 then rule ``oneRule #[]
    else if static then
      rule ``numRule #[e, mkRawNatLit (n-1), ← mkEqRefl e]
    return
  let arg (x : Expr) : M Expr := do
    let t := (family x).eta
    register t
    return t
  if let some (x, y) := realBin? e ``HAdd.hAdd then
    let args := #[← arg x, ← arg y]
    rule ``addRule args
    unless static do rule ``triangleAddRule args
  else if let some (x, y) := realBin? e ``HSub.hSub then
    unless static do rule ``triangleSubRule #[← arg x, ← arg y]
  else if let some (x, y) := realBin? e ``HMul.hMul then
    rule ``mulRule #[← arg x, ← arg y]
  else if let some (x, y) := realBin? e ``HDiv.hDiv then
    rule ``divRule #[← arg x, ← arg y]
  else
    match_expr (meta := false) e with
    | abs _ _ _ x => rule ``absRule #[← arg x]
    | Norm.norm α _ x =>
      if α == realType then rule ``normRule #[← arg x]
    | Neg.neg _ _ x => rule ``negRule #[← arg x]
    | Inv.inv _ _ x => rule ``invRule #[← arg x]
    | Real.sqrt x => rule ``sqrtRule #[← arg x]
    | Real.exp x => rule ``expRule #[family x]
    | Max.max _ _ x y => rule ``maxRule #[← arg x, ← arg y]
    | Min.min _ _ x y => rule ``minRule #[← arg x, ← arg y]
    | Nat.cast _ _ n =>
      rule ``castRule #[family n]
      castNum n
    | HPow.hPow α β _ _ x y =>
      if α == realType then
        if β.isConstOf ``Nat then
          let xt ← arg x
          rule ``powRule #[xt, family y]
          castNum y
          if let some k := natLit? y then
            if k % 2 == 0 && !y.hasLooseBVars then
              rule ``evenPowRule #[xt, y, mkRawNatLit (k/2), ← mkEqRefl y]
        if β == realType then
          let xt ← arg x
          rule ``rpowRule #[xt, ← arg y]
          if let some (a, b) := realBin? y ``HDiv.hDiv then
            rule ``rpowDivRule #[xt, family a, family b]
    | _ => pure ()
where
  castNum (n : Expr) : M Unit := do
    if let some k := natLit? n then
      if k > 0 && !n.hasLooseBVars then
        rule ``castNumRule #[n, mkRawNatLit (k-1), ← mkEqRefl n]

/-! ## Processing an eventual or scalar comparison -/

inductive Rel where
  | le | lt | eq | ne

structure Cmp where
  rel : Rel
  type : Expr
  lhs : Expr
  rhs : Expr

def cmp? (e : Expr) : Option Cmp := Id.run do
  match_expr (meta := false) e with
  | LE.le α _ a b => return some ⟨.le, α, a, b⟩
  | LT.lt α _ a b => return some ⟨.lt, α, a, b⟩
  | GE.ge α _ b a => return some ⟨.le, α, a, b⟩
  | GT.gt α _ b a => return some ⟨.lt, α, a, b⟩
  | Eq α a b => return some ⟨.eq, α, a, b⟩
  | Ne α a b => return some ⟨.ne, α, a, b⟩
  | _ => return none

def processEv (neg : Bool) (p proof : Expr) : M Unit := do
  let e := body p
  if let some ⟨r, α, a, b⟩ := cmp? e then
    unless α == realType do throwError "price: expected real comparison in {p}"
    let x := (family a).eta
    let y := (family b).eta
    register x
    register y
    match r with
    | .le => rule (if neg then ``notLeRule else ``leRule) #[x, y, proof]
    | .lt => rule (if neg then ``notLtRule else ``ltRule) #[x, y, proof]
    | .eq => rule (if neg then ``notEqRule else ``eqRule) #[x, y, proof]
    | .ne =>
      if neg then rule ``notNeRule #[x, y, proof]
      else if b.nat? == some 0 then rule ``nzRule #[x, proof]
      else throwError "price: expected disequality against 0 in {p}"
  else
    match_expr (meta := false) e with
    | And a b =>
      rule (if neg then ``notEvAndRule else ``evAndRule) #[family a, family b, proof]
    | Not a => rule (if neg then ``notEvNotRule else ``evNotRule) #[family a, proof]
    | _ => throwError "price: unsupported event {p}"

/-- Process a multiplier, given by proof of a ≤ b or a < b. -/
def multiplier (h : Claim) : M Unit := do
  let failMsg := m!"price: expected real inequality for multiplier; got {h.prop}"
  let some ⟨r, α, a, b⟩ := cmp? h.prop | throwError failMsg
  unless α == realType do throwError failMsg
  let pos ← match r with
    | .le => pure false
    | .lt => pure true
    | _ => throwError failMsg
  if a.nat? == some 0 then
    lp (LP.multiplier pos b h.proof)
  else
    let name := if pos then ``diffPos else ``diffNonneg
    let proof := mkApp3 (mkConst name) a b h.proof
    let ty ← normalize (← inferType proof)
    lp (LP.multiplier pos ty.appArg! proof)

/-! ## Dispatch and forward chaining -/

def isSign (p : Expr) : Bool := p.isAppOfArity ``NN 1 || p.isAppOfArity ``NZ 1

def signKey (p : Expr) : M Expr := do
  let x ← lp (LP.key p.appArg!)
  return mkApp p.appFn! x

def fire (proof : Expr) (r : Claim) : M Unit :=
  emit r.prop.bindingBody! (mkApp r.proof proof)

def processImp (h : Claim) : M Unit := do
  let a := h.prop.bindingDomain!
  unless isSign a && !h.prop.bindingBody!.hasLooseBVars do
    throwError "price: not an expected implication: {h.prop}"
  let k ← signKey a
  if let some proof := (← get).known[k]? then
    fire proof h
  else
    modify fun s => { s with waiting := s.waiting.alter k (fun xs => some (h :: xs.getD [])) }

def processSign (h : Claim) : M Unit := do
  let k ← signKey h.prop
  if (← get).known.contains k then return
  let rs ← modifyGet fun s =>
    (s.waiting.getD k [], { s with
      known := s.known.insert k h.proof
      waiting := s.waiting.erase k })
  for r in rs.reverse do fire h.proof r

def processLogic (h : Claim) (neg : Bool) (p : Expr) : M Unit := do
  let pr := h.proof
  match_expr (meta := false) p with
  | And a b =>
    if neg then rule ``notAndRule #[a, b, pr]
    else
      emit a (mkApp3 (mkConst ``And.left) a b pr)
      emit b (mkApp3 (mkConst ``And.right) a b pr)
  | Ev a => processEv neg a pr
  | Filter.Eventually t a _ =>
    unless t.isConstOf ``Step do throwError "price: expected event on Step"
    unless ← isDefEq p (mkApp (mkConst ``Ev) a) do
      throwError "price: expected event on the steps filter"
    processEv neg a pr
  | Price c x y =>
    register x
    register y
    rule (if neg then ``notPriceRule else ``priceRule) #[c, x, y, pr]
  | Saving c x y =>
    register x
    register y
    rule (if neg then ``notSavingRule else ``savingRule) #[c, x, y, pr]
  | Comparable c x y =>
    rule (if neg then ``notComparableRule else ``comparableRule) #[c, x, y, pr]
  | Large x =>
    register x
    rule (if neg then ``notLargeRule else ``largeRule) #[x, pr]
  | _ =>
    if neg && p.isAppOfArity ``Not 1 then
      rule ``notNotRule #[p.appArg!, pr]
    else
      let some cmp := cmp? p | throwError "price: unexpected input {h.prop}"
      if cmp.type.isConstOf ``Cut && (cmp.rel matches .le) && !neg then
        lp (LP.incline cmp.lhs cmp.rhs pr)
      else
        rule ``liftRule #[h.prop, pr]

def process (h : Claim) : M Unit := do
  if h.prop.isForall then return ← processImp h
  if isSign h.prop then return ← processSign h
  match_expr (meta := false) h.prop with
  | Weak c x => lp (LP.addFact .weak c x h.proof)
  | Strict c x => lp (LP.addFact .strict c x h.proof)
  | Bdd x => lp (LP.addFact .eq (mkConst ``base) x h.proof)
  | Or a b =>
    modify fun s => { s with branches := s.branches.enqueue ⟨a, b, h.proof⟩ }
  | Gap x y => rule ``gapRule #[x, y, h.proof]
  | Not p => processLogic h true p
  | _ => processLogic h false h.prop

def next? : M (Option Claim) :=
  modifyGet fun s =>
    if let some (c, q) := s.queue.dequeue? then
      (some c, { s with queue := q })
    else (none, s)

def saturate : M (Option Expr) := do
  while let some h ← next? do
    Core.checkSystem "price saturate"
    if h.prop.isFalse then return some h.proof
    process h
  LP.refute? (← get).lp

def reportFailure (path : Array Expr) : M Expr := do
  let s ← get
  unless s.config.diagnostics do
    throwError "price failed to find a contradiction (append `report` for diagnostics)"
  let terms ← s.terms.mapM fun t => do
    let k ← lp (LP.key t)
    let nn := if s.known.contains (mkApp (mkConst ``NN) k) then "NN" else ".."
    let nz := if s.known.contains (mkApp (mkConst ``NZ) k) then "NZ" else ".."
    return m!"{nn} {nz} {t}"
  let facts := s.lp.facts.map fun f =>
    match f.kind with
    | .eq => m!"=  [{f.cut}] {f.val}"
    | .weak => m!"≤  [{f.cut}] {f.val}"
    | .strict => m!"<  [{f.cut}] {f.val}"
  throwError "price failed. Branch choices:{indentD (toMessageData path)}\n\
    Signs:{indentD (.joinSep terms.toList "\n")}\n\
    LP facts vs 0:{indentD (.joinSep facts.toList "\n")}"

/-! ## Branching search -/

partial def refute (path : Array Expr := #[]) : M Expr := withIncRecDepth do
  if let some proof ← saturate then return proof
  let start ← get
  let some (branch, tail) := start.branches.dequeue? | reportFailure path
  let childState := { start with branches := tail }

  -- If a child contradiction does not even use its branch hypothesis,
  -- we prune and simply reuse its proof here.
  let child (p : Expr) : M Expr := do
    set childState
    let e ← withLocalDeclD `branch p fun h => do
      emit p h
      let proof ← refute (path.push p)
      return proof.abstract #[h]
    set start
    return e

  let left ← child branch.a
  if !left.hasLooseBVars then return left
  let right ← child branch.b
  if !right.hasLooseBVars then return right
  return mkApp6 (mkConst ``Or.elim) branch.a branch.b (mkConst ``False) branch.proof
    (.lam `branch branch.a left .default)
    (.lam `branch branch.b right .default)

def toClaim (proof : Expr) : M Claim := do
  let t ← instantiateMVars (← inferType proof)
  unless ← isProp t do throwError "price: not a proof: {proof}"
  if proof.hasMVar then throwError "price: metavariables in {proof}"
  return ⟨← preprocess t, proof⟩

def prove (target : Expr) (hyps scales : Array Expr) : M Expr := do
  unless ← isProp target do throwError "price: not a proposition: {target}"
  let p ← preprocess target
  let run : M Expr := do
    for hyp in hyps do
      let h ← toClaim hyp
      emit h.prop h.proof
    for scale in scales do
      let h ← toClaim scale
      multiplier h
      emit h.prop h.proof
    refute
  if p.isFalse then return ← run
  withLocalDeclD `hn (mkNot p) fun hn => do
    emit (mkNot p) hn
    let proof ← run
    return mkApp2 (mkConst ``Classical.byContradiction) p (← mkLambdaFVars #[hn] proof)

open Elab Tactic

def config (toExpand : Array Ident) (report : Bool) : TacticM Config := do
  let mut cfg : Config := { diagnostics := report }
  for id in toExpand do
    match ← Term.resolveId? id (withInfo := true) with
    | some (.const n _) =>
      unless (← getConstInfo n).hasValue do
        throwErrorAt id "price: not a definition"
      cfg := { cfg with constants := cfg.constants.push n }
    | some (.fvar f) =>
      unless (← f.getValue?).isSome do
        throwErrorAt id "price: not a let"
      cfg := { cfg with locals := cfg.locals.push f }
    | _ => throwErrorAt id "price: not a constant or local"
  return cfg

public def runPrice (facts scales : Array Term)
    (toExpand : Array Ident) (report : Bool) : TacticM Unit :=
  closeMainGoalUsing `price fun target _ => do
    let cfg ← config toExpand report
    let hyps ← facts.mapM (fun t => Term.withoutErrToSorry (elabTerm t none))
    let multipliers ← scales.mapM (fun t => Term.withoutErrToSorry (elabTerm t none))
    withNewMCtxDepth do
      let target ← instantiateMVars target
      let hyps ← hyps.mapM instantiateMVars
      let multipliers ← multipliers.mapM instantiateMVars
      (prove target hyps multipliers).run' { config := cfg }

end OAI.NumberTheory.Transcendence.CurvePeriods.Pair.Ultra.PriceTac
end

public meta section
namespace OAI.NumberTheory.Transcendence.CurvePeriods.Pair.Ultra

/-- Close a price comparison. See the documentation in this file for usage. -/
scoped syntax (name := priceTac)
  &"price"
  (colGt " [" term,* "]")?
  (colGt &" scale " "[" term,* "]")?
  (colGt " unfold " "[" ident,* "]")?
  (colGt &" report")? : tactic

elab_rules : tactic
  | `(tactic| price $[[$facts,*]]? $[scale [$scales,*]]? $[unfold [$ids,*]]? $[report%$r]?) =>
    PriceTac.runPrice
      ((facts.map (·.getElems)).getD #[])
      ((scales.map (·.getElems)).getD #[])
      ((ids.map (·.getElems)).getD #[])
      r.isSome

end OAI.NumberTheory.Transcendence.CurvePeriods.Pair.Ultra
