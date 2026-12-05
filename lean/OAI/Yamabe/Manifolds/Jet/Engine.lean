module

public import OAI.Yamabe.Manifolds.Jet.Attributes
public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Meta.Tactic.Intro
public meta import Lean.Meta.Transform

namespace OAI

/-!
# Engine of the jet tactic
-/

public meta section

namespace Yamabe.Manifolds.Jet.Engine
open Lean Meta

variable {α : Type}

initialize
  registerTraceClass `jet
  registerTraceClass `jet.detail

/-- Try an action; restore state on failure. -/
def attempt? (act : MetaM α) : MetaM (Option α) := do
  let s ← saveState
  try
    return some (← act)
  catch e =>
    trace[jet.detail] "miss: {e.toMessageData}"
    s.restore
    return none

def unify (e v : Expr) : MetaM Unit := do
  unless e == v || (← isDefEq e v) do
    throwError "can't unify {e} and {v}"

def unifyLevels (e v : Expr) : MetaM Unit := do
  -- same constant
  for a in e.constLevels!, b in v.constLevels! do
    unless a == b || (← isLevelDefEq a b) do
      throwError "can't unify levels {a} and {b}"

structure Pattern where
  head : Expr -- predicate
  args : Array Expr
  spec : GoalSpec
  body : Expr -- focal expression in context extended by `arity` bound variables

def Pattern.type (p : Pattern) : Expr := mkAppN p.head p.args

def Pattern.fn (p : Pattern) : Expr := p.args[p.spec.fnIdx]!

def Pattern.pred (p : Pattern) : Name := p.head.constName!

def mkPattern? (d : Data) (e : Expr) : Option Pattern := do
  let (_, spec, fn) ← goal? d e
  return ⟨e.getAppFn, e.getAppArgs, spec, etaBody fn spec.arity⟩

def Pattern.withBinders (p : Pattern) (k : Array Expr → MetaM α) : MetaM α := do
  -- Whnf at least default here as the function type itself may be a definition.
  let cfg ← getConfig
  withTransparency .all <|
    forallBoundedTelescope (← inferType p.fn) p.spec.arity fun xs _ => do
      unless xs.size == p.spec.arity do
        throwError "invalid [jet_goal] arity for {p.pred}"
      withConfig (fun _ => cfg) (k xs)

structure OpenRule where
  fn : Expr
  xs : Array Expr
  insts : Array MVarId
  pat : Pattern

/-- Set up proof metavariables. -/
def openRule (d : Data) (fn : Expr) : MetaM OpenRule := do
  go 1024 #[] #[] (← instantiateMVars (← inferType fn))
where
  go : Nat → Array Expr → Array MVarId → Expr → MetaM OpenRule
  | 0, _, _, _ => throwError "rule too large"
  | n+1, xs, insts, ty => do
    match ← unwrap d ty with
    | .forallE _ dom tail bi =>
      let x ← mkFreshExprMVar (dom.instantiateRev xs) (.natural)
      let insts := if bi.isInstImplicit then insts.push x.mvarId! else insts
      go n (xs.push x) insts tail
    | ty =>
      let some pat := mkPattern? d (ty.instantiateRev xs)
        | throwError "jet: invalid rule {fn}"
      return ⟨fn, xs, insts, pat⟩

/-- After matching an open rule, run instance synthesis. -/
def OpenRule.finish (r : OpenRule) : MetaM Expr := do
  go (r.insts.size+1) r.insts
  return mkAppN r.fn r.xs
where
  go : Nat → Array MVarId → MetaM Unit
  | 0, _ => throwError "synthesis out of fuel"
  | n+1, ms => do
    let mut postponed := #[]
    for m in ms do
      if ← m.isAssignedOrDelayedAssigned then continue
      let t ← instantiateMVars (← m.getType)
      match ← trySynthInstance t with
      | .some e => unify (mkMVar m) e
      | .none => throwError "can't synthesize {t}"
      | .undef => postponed := postponed.push m
    unless postponed.isEmpty do
      if postponed.size == ms.size then
        throwError "synthesis stuck at {← instantiateMVars (← postponed[0]!.getType)}"
      go n postponed

/-! ### Matching the focal expression -/

/-- Loose shape guard.
Notable restrictions:
* A rule with application body won't match a lambda body
  (unless the head is a metavariable).
* A rule syntactically constant in a binder only matches goals
  syntactically constant in the same binder.
-/
def shapeOK (arity : Nat) (p t : Expr) : Bool := Id.run do
  let f := p.getAppFn
  let g := t.getAppFn
  unless f.isMVar do
    unless p.getAppNumArgs == t.getAppNumArgs do return false
    match f with
    | .const n _ => unless g.isConstOf n do return false
    | .bvar .. | .fvar .. => unless f == g do return false
    | .lam .. => unless g.isLambda do return false
    | _ => pure ()

  if !p.hasLooseBVars then return !t.hasLooseBVars
  if arity > 1 then
    for i in [:arity] do
      if !p.hasLooseBVar i && t.hasLooseBVar i then return false
  return true

/-- Match same-head application arguments. Instance arguments that aren't
just metavariables are postponed. `skip` is for already unified arguments. -/
def unifyApp (g f : Expr) (as bs : Array Expr) (skip : List Nat := []) : MetaM Unit := do
  unless as.size == bs.size do throwError "arity mismatch"
  let info ← getFunInfoNArgs f bs.size
  let mut postponed := #[]
  for i in [:as.size] do
    if skip.contains i then continue
    let a := as[i]!
    let b := bs[i]!
    if a == b then continue
    if !a.isMVar && (info.paramInfo[i]?).any (fun p => p.binderInfo.isInstImplicit) then
      postponed := postponed.push (a,b)
    else
      unify a b
  for (a,b) in postponed do
    if a.hasExprMVar then
      if let some m ← getStuckMVar? a then
        discard <| Meta.synthPending m
    unify a b
  unless g == f do
    -- Same constant
    unifyLevels g f

/-- After shapeOK. `xs` for the extra binders. -/
def matchFocus (p t : Expr) (xs : Array Expr) : MetaM Unit := do
  let g := p.getAppFn
  if g.isMVar then
    -- Support patterns like f z i in context [..., z].
    let args := p.getAppArgs
    let suff := args.size - args.findIdx (fun a => !(headNorm a).isBVar)
    if suff > t.getAppNumArgs then throwError "arity mismatch"

    let targs := t.getAppArgs
    let suffixPairs := (args.extract (args.size-suff)).zip (targs.extract (targs.size-suff))
    for (a,b) in suffixPairs do
      if !a.hasLooseBVars && b.hasLooseBVars then throwError "varying suffix"
    unify ((p.getBoundedAppFn suff).instantiateRev xs) ((t.getBoundedAppFn suff).instantiateRev xs)
    for (a,b) in suffixPairs do unify (a.instantiateRev xs) (b.instantiateRev xs)
  else
    let a := p.instantiateRev xs
    let b := t.instantiateRev xs
    if a == b then return
    if g.isConst || g.isFVar || g.isBVar then
      unifyApp a.getAppFn b.getAppFn a.getAppArgs b.getAppArgs
    else
      unify a b

/-- Generic matcher. Unify types of binders progressively, then focus,
then remaining arguments. -/
def matchGeneric (p t : Pattern) : MetaM Unit := do
  unless shapeOK t.spec.arity p.body t.body do throwError "shape mismatch"
  t.withBinders fun xs => do
    let mut ty ← inferType p.fn
    for x in xs do
      let .forallE _ dom tail _ ← withTransparency .all <| whnf ty
        | throwError "invalid [jet_goal] arity for {p.pred}"
      unify dom (← inferType x)
      ty := tail.instantiate1 x
    matchFocus p.body t.body xs
  unifyApp p.head t.head p.args t.args [t.spec.fnIdx]

/-! ### Generic split rules -/

def splitArgs (t : Pattern) (k : Nat) : MetaM (Expr × Expr × Expr) := t.withBinders fun xs => do
  if k >= t.spec.arity || !t.body.isApp then throwError "nothing to split"
  let body := t.body.instantiateRev xs
  let varies (e : Expr) := (xs.extract k).any (fun x => e.containsFVar x.fvarId!)
  let fn := body.getAppFn
  let args := body.getAppArgs
  if varies fn then throwError "cannot split: varying head"
  let some last := (args.filter varies).back? | throwError "no varying arguments"
  let mut tuple := last
  let moving := args.filter varies
  -- Check the varying arguments' types
  for m in moving do
    let type ← instantiateMVars (← inferType m)
    if varies type then throwError "cannot split dependent arguments"
  for arg in moving.pop.reverse do tuple ← mkAppM ``Prod.mk #[arg, tuple]
  let inner ← mkLambdaFVars xs tuple
  let outer ← withLocalDeclD `y (← inferType tuple) fun y => do
    let mut f := fn
    let mut rest := y
    let mut num := moving.size
    let mut ty ← inferType fn
    for a in args do
      let mut a' := a
      if varies a then
        if num == 1 then a' := rest
        else
          a' ← mkAppM ``Prod.fst #[rest]
          rest ← mkAppM ``Prod.snd #[rest]
        num := num - 1
      let .forallE _ dom tail _ ← withTransparency .all <| whnf ty
        | throwError "cannot split dependent arguments"
      unify dom (← inferType a')
      f := mkApp f a'
      ty := tail.instantiate1 a'

    mkLambdaFVars ((xs.extract 0 k).push y) f
  if varies outer then throwError "cannot split dependent arguments"
  return (inner, outer, ← mkLambdaFVars xs body)

/-- Apply a split rule. -/
def applySplit (d : Data) (t : Pattern) (s : SplitRule) : MetaM Expr := do
  let (inner, outer, bodyFn) ← splitArgs t s.outerPrefix
  let r ← openRule d (← mkConstWithFreshMVarLevels s.name)
  unless t.pred == r.pat.pred do throwError "stale split predicate"
  let some g := r.xs[s.innerIdx]? | throwError "invalid split rule"
  let some h := r.xs[s.outerIdx]? | throwError "invalid split rule"
  unify g inner
  unify h outer
  unifyApp r.pat.head t.head r.pat.args (t.args.set! t.spec.fnIdx bodyFn)
  r.finish

/-! ### Composition utilities -/

/-- Access `z.1` or `z.2`, possibly overapplied. -/
def prodProj? (e : Expr) : Option (Bool × Expr × Nat) := do
  if let .proj ``Prod i z := e.getAppFn then
    return (i == 0, z, e.getAppNumArgs)
  let n ← e.getAppFn.constName?
  if (n == ``Prod.fst || n == ``Prod.snd) && e.getAppNumArgs >= 3 then
    return (n == ``Prod.fst, e.getArg! 2, e.getAppNumArgs - 3)
  none

def projVal? (e z : Expr) (fst : Bool) (extra : Nat) : Option Expr := do
  if z.isAppOfArity ``Prod.mk 4 then
    return mkAppN (z.getArg! (if fst then 2 else 3)) (e.getAppArgs.extract (e.getAppNumArgs - extra))
  none

/-- Head normalization including projections.
If stuck on a projection, this does not necessarily normalize the argument. -/
def headProj (e : Expr) : Expr := (go 1024 1024 e).1
where
  go : Nat → Nat → Expr → Expr × Nat
  | 0, _, e | _, 0, e => (e, 0)
  | n+1, fuel+1, e =>
    let e := headNorm e
    if let some (fst, z, extra) := prodProj? e then
      let (z, fuel) := go n fuel z
      if let some e' := projVal? e z fst extra then
        go n fuel e'
      else (e,fuel)
    else (e,fuel)

abbrev Access := List Bool
structure Scan where
  left : Nat := 2048
  seen : Std.HashSet (Nat × Access × Expr) := {}
  paths : List Access := []

/-- Find projection paths used at rigid positions in a pattern,
to help infer inner functions in composition rules. -/
def accesses (e : Expr) : List Access := (go 128 0 [] e {}).paths
where
  go : Nat → Nat → Access → Expr → Scan → Scan
  | 0, _, _, _, s => s
  | n+1, i, path, e, s => Id.run do
    unless s.left != 0 && e.looseBVarRange > i do return s
    if s.seen.contains (i,path,e) then return s
    let s := {s with left := s.left-1, seen := s.seen.insert (i,path,e)}
    let e := headNorm e
    if let some (fst,z,0) := prodProj? e then
      return go n i (fst::path) z s
    return match e with
      | .bvar j => if i == j then {s with paths := path::s.paths} else s
      | .lam _ _ b _ => go n (i+1) [] b s
      | .proj _ _ v => go n i [] v s
      | .app f a =>
        if f.getAppFn.isMVar then s else go n i [] f (go n i [] a s)
      | _ => s

/-- Create metavariables for matching a composition.
Expects `p` function body on source `Y`, `t` body on source `X`. -/
def matchComp (p t X Y : Expr) : MetaM Expr := do
  if p.getAppFn.isMVar || p.getAppFn.isBVar then throwError "not a composition rule"
  let paths := accesses p
  if paths.isEmpty then throwError "not a composition rule"
  let g ← go 128 Y paths
  let mut body := headNorm (p.instantiate1 g)
  if g.isAppOf ``Prod.mk then
    if p.isAppOf ``Prod.mk then throwError "skipping split at pair rule"
    -- Reduce projections introduced by substituting the tuple.
    body ← Core.transform body
      (pre := fun e => pure (if !e.hasLooseBVars then .done e else .continue (headNorm e)))
      (post := fun e =>
        let e' := headProj e
        pure (if e' == e then .done e else .visit e'))
  unless shapeOK 1 body t do throwError "shape mismatch"
  withLocalDeclD `z X fun z => matchFocus body t #[z]
  return mkLambda `z .default X g
where
  go : Nat → Expr → List Access → MetaM Expr
  | 0, _, _ => throwError "access too deep"
  | n+1, T, paths => do
    let l := paths.filterMap fun | true::p => some p | _ => none
    let r := paths.filterMap fun | false::p => some p | _ => none
    if l.isEmpty || r.isEmpty || paths.contains [] then
      return mkApp (← mkFreshExprMVar (← mkArrow X T)) (.bvar 0)
    let ty ← withTransparency .all <| whnf T
    unless ty.isAppOfArity ``Prod 2 do throwError "not a product"

    let A := ty.getArg! 0
    let B := ty.getArg! 1
    return mkApp4 (mkConst ``Prod.mk ty.getAppFn.constLevels!)
      A B (← go n A l) (← go n B r)

/-! ### Candidates -/

structure Candidate where
  proof : Sum FVarId Name
  priority : Nat

def Candidate.le (a b : Candidate) : Bool :=
  if a.priority == b.priority then
    match a.proof, b.proof with
    | .inl _, _ => true -- stable
    | .inr _, .inl _ => false
    | .inr n, .inr m => !Name.lt m n
  else a.priority > b.priority

/-- Local discrimination key optionally indexes on fvar head too. -/
abbrev LocalKey := Key × Option (FVarId × Nat)

def localKey (p : Pattern) : LocalKey :=
  (key p.pred p.body, p.body.getAppFn.fvarId?.map (·, p.body.getAppNumArgs))

abbrev Index := Std.HashMap LocalKey (List Candidate)

def localRules (d : Data) : MetaM Index := do
  let mut index : Index := {}
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let (ty, ns) ← conclusion d (← instantiateMVars decl.type)
    let some p := mkPattern? d ty | continue
    let k := localKey p
    let priority := if ns.isEmpty then 1500 else 1400
    index := index.insert k (⟨.inl decl.fvarId, priority⟩ :: index.getD k [])
  return index

def candidates (d : Data) (index : Index) (t : Pattern) : List Candidate :=
  let k := localKey t
  let k0 := ({pred := t.pred}, none)
  let ls := index.getD k [] ++ (if k != k0 then index.getD k0 [] else [])
  let gs := d.rules.findD k.1 [] ++ (if k.1 != k0.1 then d.rules.findD k0.1 [] else [])
  (ls ++ gs.map fun r => Candidate.mk (.inr r.name) r.priority).mergeSort Candidate.le

/-- Application strategies; each alternative is tried separately, allowing
backtracking if e.g. a strategy leaves metavariables unsolved. -/
structure Config where
  strategies : Pattern → OpenRule → List (MetaM Expr) :=
    fun t r ↦ [do matchGeneric r.pat t; r.finish]
  /-- Special cases tried before rule retrieval. -/
  fast : Pattern → Option (MetaM Expr) := fun _ => none
  /-- Also unfolded on fallback (with transparency bumped to default). -/
  unfold : List Name := []
  transparency : TransparencyMode := .instances
  fuel : Nat := 64

def unfoldEarly (n : Name) : Bool :=
  n == ``Function.comp || n == ``id || n == ``Function.const || n == ``Function.uncurry ||
  n == ``Function.curry || n == ``Prod.map || n == ``Prod.swap

def unfold? (cfg : Config) (t : Pattern) : MetaM (Option Expr) :=
  t.withBinders fun xs => do
    let e := t.body.instantiateRev xs
    let v? ← match e.getAppFn with
      | .const n _ =>
        let transparency :=
          if unfoldEarly n || cfg.unfold.contains n then .default else .instances
        withTransparency transparency (unfoldDefinition? e)
      | .fvar x => pure ((← x.getValue?).map (fun v => mkAppN v e.getAppArgs))
      | .proj .. => pure (some (← whnfCore e))
      | _ => pure none
    return v?.map fun v => headProj (v.abstract xs)

/-- Final step of matching an alternative: check universe constraints, collect
remaining subgoals, reject if anything other than proofs remains, assign. -/
def accept (before : MetavarContext) (goal : MVarId) (proof : Expr) : MetaM (Array MVarId) := do
  unless ← processPostponed (mayPostpone := false) do throwError "universe constraints"
  let mut goals := #[]
  for m in ← getMVars proof do
    if before.decls.contains m || (← m.isAssignedOrDelayedAssigned) then continue
    let ty ← instantiateMVars (← m.getType)
    unless ← m.withContext (isProp ty) do
      m.withContext do throwError "leftover metavariable {mkMVar m} : {ty}"
    m.setKind .syntheticOpaque
    goals := goals.push m
  if ← goal.isAssignedOrDelayedAssigned then throwError "goal already assigned"
  unless ← goal.checkedAssign proof do throwError "can't assign proof"
  return goals

def tryCandidate (cfg : Config) (d : Data) (goal : MVarId) (t : Pattern)
    (c : Candidate) : MetaM (Option (Array MVarId)) := attempt? do
  let before ← getMCtx
  let fn ← match c.proof with
    | .inl x => pure (mkFVar x)
    | .inr n => mkConstWithFreshMVarLevels n
  trace[jet.detail] "trying {fn}"
  let r ← openRule d fn
  unless t.pred == r.pat.pred do throwError "stale index"
  for action in cfg.strategies t r do
    if let some gs ← attempt? (do accept before goal (← action)) then
      trace[jet] "using {fn}"
      return gs
  throwError "not applicable"

def oneStep (cfg : Config) (d : Data) (idx : Index) (goal : MVarId)
    (t : Pattern) : MetaM (Option (Array MVarId)) := do
  let mut cur := {t with body := headProj t.body}
  for _ in [:24] do
    checkSystem "jet"
    if let some a := cfg.fast cur then
      if let some gs ← attempt? (do accept (← getMCtx) goal (← a)) then
        trace[jet] "fast path"
        return some gs
    for c in candidates d idx cur do
      if let some gs ← tryCandidate cfg d goal cur c then return some gs
    unless cur.body.getAppFn.constName?.any unfoldEarly do
      for s in d.splits.getD cur.pred [] do
        if let some gs ← attempt? (do
          let before ← getMCtx
          accept before goal (← applySplit d cur s)) then
          trace[jet] "using split {s.name}"
          return some gs
    let some next ← unfold? cfg cur | return none
    if next == cur.body then return none
    trace[jet.detail] "unfolded body: {next}"
    cur := {cur with body := next}
  return none

/-- Very limited same-head assumption for side goals. -/
def side (goal : MVarId) (ty : Expr) : MetaM Bool := do
  let mut candidates := #[]
  let norm := headNorm ty
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t := headNorm (← instantiateMVars d.type)
    if t == norm then
      if ← goal.checkedAssign d.toExpr then return true
    else if norm.getAppFn == t.getAppFn then
      candidates := candidates.push (t, d.toExpr)

  -- Match only; do not assign metavariables in side goals.
  for (t,e) in candidates.reverse do
    if ← withNewMCtxDepth <| checkpointDefEq (mayPostpone := false) (isDefEq t norm) then
      if ← goal.checkedAssign e then return true
  return false

/-! ### Recursion and caching -/

abbrev ContextKey := Array (FVarId × Expr × Option Expr × LocalDeclKind)
abbrev CacheKey := ContextKey × Expr

def contextKey : MetaM ContextKey := do
  return (← getLCtx).foldl (fun a d => a.push (d.fvarId, d.type, d.value?, d.kind)) #[]

structure State where
  goals : Array MVarId := #[]
  cache : Std.HashMap CacheKey (Option MVarId) := {}
  indices : Std.HashMap ContextKey Index := {}

abbrev M := StateRefT State MetaM

def index (d : Data) (k : ContextKey) : M Index := do
  if let some i := (← get).indices[k]? then return i
  let i ← localRules d
  modify fun s => {s with indices := s.indices.insert k i}
  return i

def leave (g : MVarId) : M Unit := do
  trace[jet] "stuck"
  modify fun s => {s with goals := s.goals.push g}

def exactAssumption (g : MVarId) (ty : Expr) : MetaM Bool := do
  for d in ← getLCtx do
    if !d.isImplementationDetail && d.type == ty then
      if ← g.checkedAssign d.toExpr then
        trace[jet] "exact assumption"
        return true
  return false

def run (cfg : Config) (d : Data) : Nat → MVarId → M Unit
  | 0, g => leave g
  | fuel+1, g => do
    if ← g.isAssignedOrDelayedAssigned then return
    g.withContext do
      let ty ← instantiateMVars (← g.getType)
      unless ← isProp ty do return ← leave g
      withTraceNode `jet (fun _ => return m!"{ty}") do
        if ← exactAssumption g ty then return
        let ctx ← contextKey
        let k := (ctx, ty)

        match (← get).cache[k]? with
        | some none =>
          trace[jet] "loop"
          return ← leave g
        | some (some prev) =>
          if g == prev || (← g.checkedAssign (mkMVar prev)) then
            trace[jet] "cache hit"
            return
        | none => pure ()
        modify fun s => {s with cache := s.cache.insert k none}
        let (concl, names) ← conclusion d ty
        match mkPattern? d concl with
        | none => unless ← side g ty do leave g
        | some t =>
          if !names.isEmpty then
            let (_, g') ← withTransparency .all <| g.introN names.size
            run cfg d fuel g'
          else
            match ← oneStep cfg d (← index d ctx) g t with
            | some gs => for g' in gs do run cfg d fuel g'
            | none => leave g
        modify fun s => {s with cache := s.cache.insert k (some g)}

def solve (cfg : Config) (goals : List MVarId) : MetaM (List MVarId) := do
  let d := ext.getState (← getEnv)
  let old ← getPostponed
  setPostponed {}
  try
    withConfig (fun _ => {transparency := cfg.transparency}) do
      let (_, s) ← (goals.forM (run cfg d cfg.fuel)).run {}
      s.goals.toList.filterM (fun g => return !(← g.isAssignedOrDelayedAssigned))
  finally
    setPostponed (old ++ (← getPostponed))

end Yamabe.Manifolds.Jet.Engine

end

end OAI
