module

public meta import Lean.Elab.Tactic.ElabTerm
public meta import Lean.Meta.Tactic.Apply
public meta import Lean.Meta.Tactic.Intro
public meta import Lean.Meta.Tactic.Replace
public meta import Lean.Meta.Transform

/-!
# Structural propagation of bounds

See `jets` below, and `OAI.Analysis.AsymptoticField.JetTactic` for an example. The intended
application is the jet calculus (Paper II onward), but the tactic is agnostic
to the semantics (only expects the final argument of the predicate is the output bound).

We use shallow indexing (syntactic head symbol after the specified number of arguments),
first-match commitment (to reduce backtracking costs and bound instability), strict data
flow (result bound should be fully determined once premises solved, independent of side
goals) and per-call memoization for common subexpressions.
-/

namespace OAI

public meta section

namespace Tactic.Jets
open Lean Meta

/-! ## Registry -/

structure PredInfo where
  name : Name
  /-- Position of the function argument. -/
  pos : Nat
  /-- Number of arguments to introduce for the head-symbol index. -/
  arity : Nat
  /-- Number of predicate arguments other than the bound. -/
  size : Nat
  deriving Inhabited

/-- Shallow index. -/
inductive Key where
  | const (n : Name) (args : Nat)
  | fvar (id : FVarId) (args : Nat)
  | bvar (i args : Nat)
  | lam
  | other
  /-- Wildcard, applies only on constants (functions syntactically independent of arguments). -/
  | closed
  /-- Unrestricted wildcard. -/
  | any
  deriving BEq, Hashable, Inhabited, Repr

/-- Head beta/zeta and skip metadata on application spine. Bounded
(doesn't affect correctness: fallback is just a less reduced term). -/
def headNorm (e : Expr) (fuel : Nat := 256) : Expr :=
  match fuel with
  | 0 => e
  | n + 1 =>
    match e.getAppFn with
    | .mdata _ f => headNorm (mkAppN f e.getAppArgs) n
    | .letE _ _ v b _ => headNorm (mkAppN (b.instantiate1 v) e.getAppArgs) n
    | .lam .. => if e.isApp then headNorm (e.getAppFn.beta e.getAppArgs) n else e
    | _ => e

/-- Compute key and constancy, given base (predicate applied to all args *except* bound).
Loose bound variables in `base` stand for pattern variables (hence wildcard index). -/
def PredInfo.key (p : PredInfo) (base : Expr) : Key × Bool :=
  let f := base.getAppArgs[p.pos]!
  let xs := (Array.range p.arity).map Expr.bvar
  let body := headNorm <| (f.liftLooseBVars 0 p.arity).betaRev xs
  let closed := !body.hasLooseBVars ||
    (base.hasLooseBVars && !(Array.range p.arity).any body.hasLooseBVar)
  let args := body.getAppNumArgs
  let key := match body.getAppFn with
    | .const n _ => .const n args
    | .fvar id => .fvar id args
    | .bvar i =>
      if i < p.arity then Key.bvar i args
      else if closed then .closed else .any
    | .lam .. => .lam
    | _ => .other
  (key, closed)

inductive Source where
  | global (name : Name)
  | hint (expr type : Expr)

structure Rule where
  key : Key
  src : Source
  prio : Nat

inductive Entry where
  | pred (p : PredInfo)
  | rule (pred : Name) (r : Rule)
  | mono (pred lemmaName : Name)
  deriving Inhabited

structure Registry where
  preds : NameMap PredInfo := {}
  rules : Std.HashMap (Name × Key) (List Rule) := {}
  mono : NameMap Name := {}
  deriving Inhabited

def Registry.add (s : Registry) : Entry → Registry
  | .pred p => { s with preds := s.preds.insert p.name p }
  | .rule n r =>
    let k := (n, r.key)
    { s with rules := s.rules.insert k (r :: s.rules.getD k []) }
  | .mono n lemmaName => { s with mono := s.mono.insert n lemmaName }

def Registry.candidates (s : Registry) (p : PredInfo) (base : Expr) : List Rule :=
  let (key, closed) := p.key base
  let get k := s.rules.getD (p.name, k) []
  (get key ++ (if closed then get .closed else []) ++ get .any).mergeSort fun r t =>
    match r.src, t.src with
    | .hint .., .global .. => true
    | .global .., .hint .. => false
    | _, _ => r.prio >= t.prio

initialize registry : SimpleScopedEnvExtension Entry Registry ←
  registerSimpleScopedEnvExtension { addEntry := Registry.add, initial := {} }

def Registry.parse? (s : Registry) (type : Expr) : Option (PredInfo × Expr × Expr) := do
  let .app base bound := type.consumeMData | none
  let p ← s.preds.find? (← base.getAppFn.constName?)
  guard (base.getAppNumArgs == p.size)
  return (p, base, bound)

def stripForall (type : Expr) (n : Nat := 0) : Nat × Expr :=
  match type with
  | .forallE _ _ b _ => stripForall b (n + 1)
  | _ => (n, type)

def Registry.rule (s : Registry) (src : Source) (type : Expr) (prio : Nat) : CoreM Entry := do
  let some (p, base, _) := s.parse? (stripForall type).2
    | throwError "expected jet_pred conclusion, got{indentExpr type}"
  return .rule p.name ⟨(p.key base).1, src, prio⟩

/-- `jet_pred f n`: register a predicate. `f` is its function argument, `n` (default 1)
is the number of lambdas to open for the head-symbol index. Must end with bound argument.
Ensure unique registration (and use public declarations). -/
syntax (name := jetPredAttr) "jet_pred" ppSpace ident (ppSpace num)? : attr

initialize registerBuiltinAttribute {
  name := `jetPredAttr
  descr := "predicate for jets"
  add := fun decl stx kind => do
    let `(attr| jet_pred $f $[$n]?) := stx | throwError "unexpected syntax"
    let rec args : Expr → List Name
      | .forallE n _ b _ => n.eraseMacroScopes :: args b
      | _ => []
    let names := args (← getConstInfo decl).type
    let pos := names.idxOf f.getId.eraseMacroScopes
    unless pos + 1 < names.length do
      throwError "expected function binder {f} before final bound argument"
    let arity := n.map (·.getNat) |>.getD 1
    if arity > 10000 then throwError "arity too large"
    registry.add (.pred ⟨decl, pos, arity, names.length - 1⟩) kind
}

/-- Register propagation lemma for `jets`, optional priority. Use public declarations
(or `local` to register within one file). -/
syntax (name := jetRuleAttr) "jet_rule" (ppSpace prio)? : attr

initialize registerBuiltinAttribute {
  name := `jetRuleAttr
  descr := "propagation rule for jets"
  add := fun decl stx kind => do
    let s := registry.getState (← getEnv)
    let prio ← getAttrParamOptPrio stx[1]
    registry.add (← s.rule (.global decl) (← getConstInfo decl).type prio) kind
}

/-- Register monotonicity lemma `... → pred ... A → A ≤ B → pred ... B`.
At most one public lemma per predicate. -/
syntax (name := jetMonoAttr) "jet_mono" : attr

initialize registerBuiltinAttribute {
  name := `jetMonoAttr
  descr := "monotonicity for jets"
  add := fun decl _ kind => do
    let s := registry.getState (← getEnv)
    let (n, type) := stripForall (← getConstInfo decl).type
    let some (p, _, _) := s.parse? type | throwError "expected jet_pred conclusion"
    if n < 2 then throwError "expected two premises"
    registry.add (.mono p.name decl) kind
}

initialize registerTraceClass `OAI.Tactic.Jets.search

/-! ## Pattern matching -/

def unify (p t : Expr) : MetaM Unit := do
  let p ← instantiateMVars p
  unless p == t || (← isDefEq p t) do
    throwError "jet pattern mismatch:{indentExpr p}\nand{indentExpr t}"

/-- Match the function subexpression of a rule (`p`, metavariables for its binders)
against the target `t`. Success implies definitional equality, but prefer structural
decomposition and Miller pattern assignment so subgoals are syntactically predictable.
Split applications `?f x ?i` even when ordinary unification would not; this lets us
use component-projection rules. -/
partial def matchFn (p t : Expr) (xs : Array Expr := #[]) : MetaM Unit := withIncRecDepth do
  Core.checkSystem "jets"
  let p := headNorm (← instantiateMVars p)
  let t := headNorm t
  if !p.hasExprMVar then return ← unify p t
  if let .lam n d b _ := p then
    let domain ← if t.isLambda then pure t.bindingDomain! else do
      let .forallE _ d' _ _ ← whnf (← inferType t)
        | throwError "not a function:{indentExpr t}"
      pure d'
    unify d domain
    return ← withLocalDeclD n domain fun x =>
      matchFn (b.instantiate1 x) (mkApp t x) (xs.push x)
  let f := p.getAppFn
  if f.isMVar then
    if p.getAppArgs.all (xs.contains ·) then
      return ← unify p t
    if let .app u v := t then
      matchFn p.appFn! u xs
      return ← matchFn p.appArg! v xs
    throwError "expected application, got{indentExpr t}"
  let g := t.getAppFn
  if p.isApp && p.getAppNumArgs == t.getAppNumArgs &&
      (f == g || (f.isConst && g.isConstOf f.constName!)) then
    unify f g
    for a in p.getAppArgs, b in t.getAppArgs do
      matchFn a b xs
  else
    unify p t

/-! ## One step -/

structure Step where
  args : Array Expr
  proof : Expr
  bound : Expr

/-- Instantiate a candidate, including synthesizing missing instance arguments.
The target base must be ground. On success `step.proof : base step.bound`. -/
def step (src : Source) (goal : MVarId) (info : PredInfo) (t : Expr) : MetaM Step := do
  let (lemmaExpr, type) ← match src with
    | .global n =>
      let e ← mkConstWithFreshMVarLevels n
      pure (e, ← inferType e)
    | .hint e type => pure (e, type)
  trace[OAI.Tactic.Jets.search] "trying {lemmaExpr}"
  let (args, bis, type) ← forallMetaTelescope type
  let .app p bound := type.consumeMData | throwError "invalid rule"
  if p.getAppNumArgs != t.getAppNumArgs then throwError "predicate arity mismatch"
  unify p.getAppFn t.getAppFn
  for a in p.getAppArgs, b in t.getAppArgs, i in [:t.getAppNumArgs] do
    if i == info.pos then matchFn a b else unify a b
  synthAppInstances `jets goal args bis false false
  return ⟨args, mkAppN lemmaExpr args, bound⟩

def select (s : Registry) (goal : MVarId) (info : PredInfo) (base : Expr) : MetaM Step := do
  let saved ← saveState
  for rule in s.candidates info base do
    try return ← step rule.src goal info base
    catch ex =>
      trace[OAI.Tactic.Jets.search] "failed: {ex.toMessageData}"
      saved.restore
  throwError
    "jets: no rule matches{indentExpr base}\n(use set_option trace.OAI.Tactic.Jets.search true)"

structure Result where
  bound : Expr
  proof : Expr

structure State where
  /-- `none` means on active stack. -/
  cache : Std.HashMap Expr (Option Result) := {}
  goals : Array MVarId := #[]

abbrev M := StateRefT State MetaM

def assign (goal : MVarId) (proof : Expr) : MetaM Unit := do
  if (← goal.isAssignedOrDelayedAssigned) || !(← occursCheck goal proof) then
    throwError "jets: cyclic dependency"
  goal.assign proof

def defer (goal : MVarId) : M Unit :=
  modify fun st => { st with goals := st.goals.push goal }

/-- Given inferred result, match against the goal or weaken via monotonicity rule. -/
def finish (s : Registry) (info : PredInfo) (goal : MVarId) (base bound : Expr)
    (result : Result) : M Unit := do
  let bound ← instantiateMVars bound
  if bound.hasExprMVar then
    -- Strict data flow: output bounds must unify exactly.
    unless ← withAssignableSyntheticOpaque <| isDefEq bound result.bound do
      throwError "jets: output bound{indentExpr bound}\ncan't unify with{indentExpr result.bound}"
    return ← assign goal result.proof
  let some lemmaName := s.mono.find? info.name
    | throwError "jets: need [jet_mono] lemma for {info.name}"
  let lemmaExpr ← mkConstWithFreshMVarLevels lemmaName
  let (args, bis, conclusion) ← forallMetaTelescope (← inferType lemmaExpr)
  let some premise := args[args.size - 2]? | throwError "invalid jet_mono lemma"
  -- Unify arguments one at a time (doesn't assume the predicate is irreducible).
  samePred conclusion (mkApp base bound)
  samePred (← premise.mvarId!.getType) (mkApp base result.bound)
  assign premise.mvarId! result.proof
  synthAppInstances `jets goal args bis false false
  for arg in args do
    if !(← arg.mvarId!.isAssignedOrDelayedAssigned) then defer arg.mvarId!
  assign goal (← instantiateMVars (mkAppN lemmaExpr args))
where
  samePred (p t : Expr) : MetaM Unit := do
    let p := p.consumeMData
    if p.getAppNumArgs != t.getAppNumArgs then throwError "invalid jet_mono lemma"
    unify p.getAppFn t.getAppFn
    for a in p.getAppArgs, b in t.getAppArgs do unify a b

/-! ## Search -/

/-- Solve the target `pred ... B`, unifying `B` with an inferred bound if not ground and
otherwise deferring a weakening side-goal. Invariant: the cache is valid in the goal lctx.
We only ever extend this context (for premises with binders), restoring the old cache
on return from such scopes. -/
partial def solve (s : Registry) (goal : MVarId) : M Unit :=
  withIncRecDepth <| goal.withContext do
    Core.checkSystem "jets"
    let type ← instantiateMVars (← goal.getType)
    let some (info, base, target) := s.parse? type
      | throwError "jets: expected registered predicate, got{indentExpr type}"
    if base.hasExprMVar then throwError "jets: metavariables in{indentExpr base}"
    withTraceNode `jets (fun _ => return m!"{base}") do
      if let some hit := (← get).cache[base]? then
        let some result := hit | throwError "jets: detected loop at{indentExpr base}"
        return ← finish s info goal base target result
      modify fun st => { st with cache := st.cache.insert base none }
      let chosen ← select s goal info base
      for arg in chosen.args do
        let m := arg.mvarId!
        unless ← m.isAssignedOrDelayedAssigned do
          let (n, type) := stripForall (← instantiateMVars (← m.getType))
          if (s.parse? type).isNone then
            defer m
          else if n == 0 then
            solve s m
          else
            let cache := (← get).cache
            solve s (← m.introN n).2
            modify fun st => { st with cache }
      let bound ← instantiateMVars chosen.bound
      if bound.hasExprMVar then throwError "jets: underdetermined bound{indentExpr bound}"
      let result := { bound, proof := ← instantiateMVars chosen.proof }
      modify fun st => { st with cache := st.cache.insert base (some result) }
      finish s info goal base target result

def Registry.addHyps (s : Registry) : MetaM Registry := do
  let mut s := s
  for decl in ← getLCtx do
    unless decl.isImplementationDetail do
      let type ← instantiateMVars decl.type
      if (s.parse? type).isSome && !type.hasExprMVar then
        s := s.add (← s.rule (.hint decl.toExpr type) type 0)
  return s

def run (hints : Array Expr) (hyps : Bool) (goal : MVarId) : MetaM (List MVarId) :=
  goal.withContext do
    goal.checkNotAssigned `jets
    let mut s := registry.getState (← getEnv)
    if hyps then s ← s.addHyps
    for h in hints, i in [:hints.size] do
      let h ← instantiateMVars h
      let type ← instantiateMVars (← inferType h)
      if h.hasExprMVar || type.hasExprMVar then throwError "jets: metavariables in hint {h}"
      s := s.add (← s.rule (.hint h type) type (hints.size - i))
    let (_, st) ← withReducibleAndInstances <| solve s goal |>.run {}
    let goals ← st.goals.filterM fun m => not <$> m.isAssignedOrDelayedAssigned
    for m in ← getMVarsNoDelayed (.mvar goal) do
      unless goals.contains m do throwError "jets: unexpected metavariable {m}"
    goals.toList.mapM fun m => m.withContext do
      let t ← instantiateMVars (← m.getType)
      unless ← isProp t do throwError "jets: unsolved argument of type{indentExpr t}"
      m.setKind .syntheticOpaque
      m.replaceTargetDefEq (← Core.betaReduce t)

open Lean.Elab Tactic

/-- `jets` or `jets [rule₁, ...]` synthesizes a bound and leaves side goals (including
the final comparison). `jets only` (also with `[...]`) disables automatic local hyps.

* Goal is `P ... f ... B` (`P` tagged `jet_pred f`). Infer a bound for function `f`,
  then compare to `B` by `jet_mono`. If `B` contains a metavariable, must unify the inferred
  bound with it instead. Other inputs must be ground. Same recursively for rule premises.
* Rules: (1) explicit hints in given order (terms without holes; a bare identifier can
  have implicit binders); (2) local hypotheses without binders (unless `only`); (3)
  `jet_rule`s by decreasing priority. Matches the rule conclusion **except the bound**,
  synthesizes missing instances, commits (no backtracking!), solves `jet_pred` premises
  from left to right recursively. Bound must then be determined, and any unsolved premises
  must be propositions. Returns them (and comparisons with requested bounds) as goals.
* Syntactic heads required. Predicate constant must be exposed. Function indexed by
  head symbol and arity after applying to a fresh variable (or `n` variables as specified
  by `jet_pred f n`), up to head beta/zeta. Head wildcards allowed (variable patterns; e.g.
  `fun _ => c`, matches only if syntactically constant; or `fun x => g x i`, splits the
  last app). Ordinary keys before constant wildcard before general wildcard at same
  priority. Matches via combination of structural and defeq (`.instances`). Use lambda
  rules with Miller patterns (`fun x => op (f x) (g x)`); won't invent generic compositions.
* Use `set_option trace.OAI.Tactic.Jets.search true` to debug. Adding/changing rules can break downstream
  proofs. Consider registering rules `local` for experimentation.
-/
syntax (name := jetsTac) &"jets" (&" only")? (" [" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| jets $[only%$o]? $[[$hints,*]]?) => withMainContext do
    let hs ← if let some hints := hints then
      hints.getElems.mapM fun term => withRef term <| elabTermForApply term false
    else pure #[]
    liftMetaTactic <| run hs o.isNone

end Tactic.Jets

end

end OAI
