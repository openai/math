module

public import OAI.Yamabe.Manifolds.Differentiate.Attributes
public meta import Lean.Elab.Tactic.Conv.Basic
public meta import Lean.Elab.Tactic.Config
public meta import Std.Data.HashMap.AdditionalOperations

namespace OAI

/-!
# The `dy` derivative computation tactic (core engine)

This module defines `dy_core`, for use without a default side-condition discharger.
-/

public meta section

namespace Yamabe.Manifolds.Differentiate

open Lean Meta Elab Tactic

structure Config where
  /-- Use fallback chain rules. -/
  chain : Bool := true
  /-- Use fallback function evaluation rules. -/
  eval : Bool := true
  /-- Descend inside the function of an unhandled derivative node. -/
  inside : Bool := false
  /-- Descend under lambdas and forall-Prop. -/
  under : Bool := true
  /-- One rewrite per outermost matched node; don't recurse on rhs. -/
  single : Bool := false
  /-- Fail if no rule fired. -/
  failIfUnchanged : Bool := true
  /-- Try closing a changed target by reflexivity. -/
  rfl : Bool := true
  /-- Run default side-condition discharger, if any. -/
  jet : Bool := true
  /-- Limit successful rewrites. -/
  maxSteps : Nat := 500
  deriving Inhabited

declare_config_elab elabConfig Config

initialize registerTraceClass `dy
initialize registerTraceClass `dy.tryRule
initialize registerTraceClass `dy.rules

/-! ## Indexing

Rules share an index bucket if their left sides have the same shape:

* operator name (modulo `dy_abbrev`),
* number of arguments and any surrounding `DFunLike.coe` applications,
* and a key for the η-long body of the differentiated function.

No delta reduction to compute that body.
-/

structure Op where
  fnIdx : Nat
  arity : Nat
  deriving Inhabited

structure Ops where
  ops : NameMap Op := {}
  wrappers : NameMap DefinitionVal := {}
  deriving Inhabited

structure Shape where
  op : Name
  nargs : Nat
  coes : List Nat := [] -- outermost first
  deriving Inhabited, Hashable, BEq

inductive Key where
  | const
  | head (name : Name) (nargs : Nat)
  | var (id : FVarId) (nargs : Nat)
  | bvar (idx nargs : Nat)
  | lam
  | any
  | chain
  | eval
  deriving Inhabited, Hashable, BEq

/-- Reduce β, let, annotations at head. -/
def headNorm (e : Expr) : Expr :=
  go 2048 e
where
  go : Nat → Expr → Expr
    | 0, e => e
    | n+1, e =>
      match e.getAppFn with
      | .lam .. => if e.isApp then go n e.headBeta else e
      | .letE _ _ v b _ => go n (mkAppN (b.instantiate1 v) e.getAppArgs)
      | .mdata _ f => go n (mkAppN f e.getAppArgs)
      | _ => e

def etaBody (fn : Expr) (arity : Nat) : Expr :=
  headNorm <| mkAppN (fn.liftLooseBVars 0 arity)
    (Array.ofFn fun i : Fin arity => .bvar (arity - 1 - i.val))

def bodyKey (body : Expr) (arity : Nat) : Key :=
  if independent then .const else
  match body.getAppFn with
  | .const name _ => .head name body.getAppNumArgs
  | .fvar id => .var id body.getAppNumArgs
  | .bvar idx => if idx < arity then .bvar idx body.getAppNumArgs else .any
  | .lam .. => .lam
  | _ => .any
where
  independent : Bool :=
    -- With loose bvars beyond arity when indexing; derivative argument bvars are 0...arity.
    if body.looseBVarRange <= arity then !body.hasLooseBVars
    else !(List.range arity).any body.hasLooseBVar

structure Focus where
  shape : Shape
  op : Op
  fn : Expr
  /-- Whole expression with wrappers normalized along the path to the operator. -/
  norm : Expr
  /-- Only topmost head normalized. -/
  root : Expr
  deriving Inhabited

def focus? (ops : Ops) (e : Expr) : Option Focus :=
  go 128 e
where
  go : Nat → Expr → Option Focus
  | 0, _ => none
  | fuel+1, e => do
    let e := headNorm e
    let .const name us := e.getAppFn | none
    if let some op := ops.ops.get? name then
      if op.fnIdx < e.getAppNumArgs then
        return { shape := { op := name, nargs := e.getAppNumArgs }
                 op, fn := e.getArg! op.fnIdx, norm := e, root := e }
      else
        none
    else if let some val := ops.wrappers.get? name then
      go fuel (mkAppN (val.value.instantiateLevelParams val.levelParams us) e.getAppArgs)
    else if name == `DFunLike.coe && 4 < e.getAppNumArgs then
      let p ← go fuel (e.getArg! 4)
      let norm := mkAppN e.getAppFn (e.getAppArgs.set! 4 p.norm)
      return { p with norm, root := e, shape := { p.shape with coes := e.getAppNumArgs :: p.shape.coes } }
    else none

inductive Source where
  | decl (name : Name)
  | hyp (id : FVarId)
  deriving Inhabited

instance : ToMessageData Source where
  toMessageData
    | .decl n => m!"{n}"
    | .hyp i => m!"{mkFVar i}"

structure Rule where
  source : Source
  priority : Nat
  /-- For chain/eval, indices of the two named theorem arguments. -/
  params? : Option (Nat × Nat) := none
  deriving Inhabited

structure Context extends Ops where
  config : Config
  rules : Std.HashMap (Shape × Key) (List Rule) := {}
  deriving Inhabited

def binderNames (type : Expr) : Expr × Array Name :=
  go 2048 type #[]
where
  go : Nat → Expr → Array Name → Expr × Array Name
    | 0, t, ns => (t, ns)
    | fuel+1, t, ns =>
      match headNorm t with
      | .forallE n _ b _ => go fuel b (ns.push n.eraseMacroScopes)
      | result => (result, ns)

def collectOps (entries : List Entry) : MetaM Ops := do
  let mut ops : Ops := {}
  let env ← getEnv
  for e in entries do
    match e.spec with
    | .op fn arity =>
      if ops.ops.contains e.name then continue
      let some info := env.find? e.name | continue
      let some fnIdx := (binderNames info.type).2.idxOf? fn.eraseMacroScopes
        | trace[dy.rules] "operator {e.name}: binder {fn} not found"; continue
      ops := { ops with ops := ops.ops.insert e.name { fnIdx, arity } }
    | .wrapper =>
      let some (.defnInfo val) := env.find? e.name
        | trace[dy.rules] "wrapper {e.name} must be an exposed abbrev"; continue
      ops := { ops with wrappers := ops.wrappers.insert e.name val }
    | _ => pure ()
  return ops

def indexRule (ops : Ops) (source : Source) (type : Expr) (priority : Nat)
    (kind : Kind) : Except String ((Shape × Key) × Rule) := do
  let (result, names) := binderNames type
  let some (_, lhs, _) := result.eq? | throw "equation expected"
  let some p := focus? ops lhs | throw "left side not a dy_op application"
  let idx (n : Name) : Except String Nat :=
    match names.idxOf? n.eraseMacroScopes with
    | some i => .ok i
    | none => .error s!"binder {n} not found"
  let (key, params?) ← match kind with
    | .direct => pure (bodyKey (etaBody p.fn p.op.arity) p.op.arity, none)
    | .chain i o => pure (.chain, some (← idx i, ← idx o))
    | .eval f i => pure (.eval, some (← idx f, ← idx i))
  return ((p.shape, key), { source, priority, params? })

def mkContext (config : Config) (extra : Array Source := #[]) (excluded : NameSet := {})
    (only : Bool := false) : MetaM Context := do
  let env ← getEnv
  let entries := ext.getState env
  let ops ← collectOps entries
  let mut rules : Std.HashMap (Shape × Key) (List Rule) := {}
  unless only do
    for e in entries.reverse do
      let .rule priority kind := e.spec | continue
      if excluded.contains e.name then continue
      let some info := env.find? e.name | continue
      match indexRule ops (.decl e.name) info.type priority kind with
      | .ok (k, r) => rules := rules.alter k fun xs => some (r :: xs.getD [])
      | .error msg => trace[dy.rules] "ignoring {e.name}: {msg}"
  for src in extra.reverse do
    let type ← match src with
      | .decl n => pure (← getConstInfo n).type
      | .hyp id => instantiateMVars (← id.getType)
    match indexRule ops src type 100000 .direct with
    | .ok (k, r) => rules := rules.alter k fun xs => some (r :: xs.getD [])
    | .error msg => throwError "{src}: {msg}"
  rules := rules.map fun _ rs => rs.mergeSort (·.priority >= ·.priority)
  return { ops with config, rules }

/-! ## Matching a rule

Every binder must be determined by matching the LHS (plus a syntactic
split for fallback rules) and instance synthesis, except for independent
side conditions in Prop. Export the rule instantiation and side conditions
from the temporary matching metavariable context. No proof search or other
tactics run during rewriting.
-/

def synthInsts (xs : Array Expr) (bis : Array BinderInfo) (allowStuck := false) : MetaM Unit := do
  for _ in [:xs.size + 1] do
    let mut pending? := none
    let mut progress := false
    for x in xs, bi in bis do
      if bi.isInstImplicit && !(← x.mvarId!.isAssigned) then
        let type ← instantiateMVars (← inferType x)
        if let .some val ← trySynthInstance type then
          unless ← isDefEq x val do throwError "instance conflict at {val}"
          progress := true
        else pending? := pending?.orElse fun _ => some type
    let some pending := pending? | return
    unless progress do
      if allowStuck then return
      throwError "failed to synthesize{indentExpr pending}"
  throwError "failed to synthesize instances"

inductive Arg where
  | val (value : Expr)
  | side (type : Expr)
  deriving Inhabited

structure Step where
  source : Source
  proof : Expr
  args : Array Arg
  rhs : Expr
  deriving Inhabited

def exportArg (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  if e.hasExprMVar || (← hasAssignableMVar e) then throwError "unresolved metavariable in{indentExpr e}"
  return e

def tryRule (ctx : Context) (p : Focus) (rule : Rule)
    (split? : Option (Expr × Expr)) : MetaM Step :=
  withNewMCtxDepth <| withReducibleAndInstances do
    let proof ← match rule.source with
      | .decl n => mkConstWithFreshMVarLevels n
      | .hyp id => pure (mkFVar id)

    let (xs, bis, type) ← forallMetaTelescopeReducing (← instantiateMVars (← inferType proof))
    let some (_, lhs, rhs) := (headNorm type).eq? | throwError "expected equation"
    let some q := focus? ctx.toOps lhs | throwError "expected operator on left"
    if let some (i, j) := rule.params? then
      let some (a, b) := split? | throwError "expected split"
      let (some x, some y) := (xs[i]?, xs[j]?) | throwError "binder index out of range"
      unless ← isDefEq x a <&&> isDefEq y b do
        throwError "failed to constrain @{rule.source} using {a}, {b}"
    let matched ← if ← isDefEq q.norm p.norm then pure true
      else if split?.isSome then do
        -- Especially for evaluation at `i`, synthesize instances on a
        -- whole family to determine higher-order parameters before the
        -- LHS attempts to unify their specializations at `i`.
        synthInsts xs bis true
        isDefEq q.norm p.norm
      else pure false
    unless matched do
      throwError "lhs mismatch{indentExpr q.norm}"
    synthInsts xs bis
    unless ← processPostponed false do throwError "unresolved universe constraint"
    let proof ← exportArg proof
    let rhs ← exportArg rhs
    if rhs == p.norm then throwError "both sides equal"
    let args ← xs.mapM fun x => do
      if ← x.mvarId!.isAssigned then return Arg.val (← exportArg x)
      let type ← exportArg (← inferType x)
      unless ← isProp type do throwError "missing argument of type{indentExpr type}"
      return .side type
    return { source := rule.source, proof, args, rhs }

def tryRules (ctx : Context) (p : Focus) (rules : List Rule)
    (split? : Option (Expr × Expr) := none) : MetaM (Option Step) := do
  for rule in rules do
    checkSystem "dy"
    try
      return some (← tryRule ctx p rule split?)
    catch ex =>
      trace[dy.tryRule] "{p.norm}\nrule {rule.source}: {ex.toMessageData}"
  return none

def binder? (e : Expr) : MetaM (Option Expr) := do
  let t ← whnfD (← inferType e)
  return if t.isForall then some t else none

def lam (binder body : Expr) : Expr :=
  .lam binder.bindingName! binder.bindingDomain! body binder.binderInfo

/-- Last argument constant, e.g. `f x i`. -/
def evalSplit? (fn body : Expr) : MetaM (Option (Expr × Expr)) := do
  let .app r i := body | return none
  if i.hasLooseBVars || !r.hasLooseBVars then return none
  let some dom ← binder? fn | return none
  return some ((lam dom r).eta, i)

/-- One varying argument, not already the variable itself.

Use the type at the constant prefix to check that the argument
can be abstracted safely (nondependent application unless last).
-/
def chainSplit? (fn body : Expr) : MetaM (Option (Expr × Expr)) := do
  let f := body.getAppFn
  if f.hasLooseBVars then return none
  let args := body.getAppArgs
  let some i := args.findIdx? (·.hasLooseBVars) | return none
  let varying := args[i]!
  let v := headNorm varying
  if v.isBVar || !v.hasLooseBVars then return none
  if (args.extract (i+1)).any (·.hasLooseBVars) then return none
  let some dom ← binder? fn | return none
  let some mid ← binder? (mkAppN f (args.extract 0 i)) | return none
  if i+1 < args.size && mid.bindingBody!.hasLooseBVars then return none
  let inner := lam dom varying
  let outer := lam mid (mkAppN f (args.set! i (.bvar 0)))
  return some (inner.eta, outer.eta)

def step? (ctx : Context) (p : Focus) : MetaM (Option Step) := do
  let rules k := ctx.rules.getD (p.shape, k) []
  let body := etaBody p.fn p.op.arity
  let key := bodyKey body p.op.arity
  if let some r ← tryRules ctx p (rules key) then return some r
  if key != .any then
    if let some r ← tryRules ctx p (rules .any) then return some r
  unless p.op.arity == 1 && body.hasLooseBVars do return none
  if ctx.config.eval then
    let rs := rules .eval
    unless rs.isEmpty do
      if let some s ← evalSplit? p.fn body then
        if let some r ← tryRules ctx p rs s then return some r
  if ctx.config.chain then
    let rs := rules .chain
    unless rs.isEmpty do
      if let some s ← chainSplit? p.fn body then return ← tryRules ctx p rs s
  return none

/-! ## Traversal and proof -/

structure Rewrite where
  rhs : Expr
  /-- Proof of `old = rhs`. -/
  proof : Expr
  deriving Inhabited

def trans (old : Expr) (r : Rewrite) (s? : Option Rewrite) : MetaM Rewrite := do
  let some s := s? | return r
  let type ← inferType old
  let c := mkConst ``Eq.trans [← getLevel type]
  return ⟨s.rhs, mkApp6 c type old r.rhs s.rhs r.proof s.proof⟩

abbrev CacheKey := Option FVarId × Expr

inductive Status where
  | visiting
  | done (r? : Option Rewrite)
  deriving Inhabited

structure State where
  cache : Std.HashMap CacheKey Status := {}
  reach : Std.HashMap Expr Bool := {}
  side : Std.HashMap CacheKey Expr := {}
  goals : Array MVarId := #[]
  steps : Nat := 0

abbrev M := StateRefT State MetaM

def scopeId : M (Option FVarId) := do
  -- Cache per local context. We only extend the initial context.
  let lctx ← getLCtx
  return if lctx.isEmpty then none else lctx.lastDecl.map (·.fvarId)

/-- Cheap pruning: no operator symbol (or wrapper) here? -/
def might (ctx : Context) (e : Expr) : M Bool :=
  go 256 e
where
  go : Nat → Expr → M Bool
    | 0, _ => return true
    | fuel+1, e => do
      if let some b := (← get).reach.get? e then return b
      let yes ← match e with
        | .app f a => go fuel f <||> go fuel a
        | .lam _ _ b _ => go fuel b
        | .forallE _ _ b _ => go fuel b
        | .letE _ _ v b _ => go fuel v <||> go fuel b
        | .mdata _ b => go fuel b
        | .const n _ => pure (ctx.ops.contains n || ctx.wrappers.contains n)
        | _ => pure false
      modify fun s => { s with reach := s.reach.insert e yes }
      return yes

def sideGoal (type : Expr) : M Expr := do
  let key : CacheKey := (← scopeId, type)
  if let some proof := (← get).side.get? key then return proof
  let proof ← mkFreshExprSyntheticOpaqueMVar type
  modify fun s => { s with goals := s.goals.push proof.mvarId!, side := s.side.insert key proof }
  return proof

abbrev Visit := Expr → M (Option Rewrite)

def useStep (ctx : Context) (visit : Visit) (e : Expr) (step : Step) : M Rewrite := do
  if (← get).steps >= ctx.config.maxSteps then
    throwError "dy exceeded maxSteps ({ctx.config.maxSteps})"
  modify fun s => { s with steps := s.steps + 1 }
  trace[dy] "{step.source}: {e} ==> {step.rhs}"
  let args ← step.args.mapM fun
    | .val v => pure v
    | .side type => sideGoal type
  let r := { rhs := step.rhs, proof := mkAppN step.proof args }
  if ctx.config.single then return r
  trans e r (← visit step.rhs)

def appCongr (ctx : Context) (visit : Visit) (f a : Expr) : M (Option Rewrite) := do
  let r? ← visit f
  let g := (r?.map (·.rhs)).getD f
  -- Don't differentiate inside the function argument of an operator by default.
  let op? := g.getAppFn.constName?.bind ctx.ops.get?
  let opaqueArg := !ctx.config.inside && op?.any (·.fnIdx == g.getAppNumArgs)
  let descend ← if opaqueArg then pure false else might ctx a
  if !descend && r?.isNone then return none
  let some t ← binder? g | throwError "expected function, got {g}"
  let α := t.bindingDomain!
  let β := t.bindingBody!
  let s? ← if descend && !β.hasLooseBVars then visit a else pure none
  if r?.isNone && s?.isNone then return none
  let us := [← getLevel α, ← getLevel (β.instantiate1 a)]
  match r?, s? with
  | some r, some s =>
    return some ⟨mkApp g s.rhs, mkApp8 (mkConst ``congr us) α β f g a s.rhs r.proof s.proof⟩
  | some r, none =>
    return some ⟨mkApp g a, mkApp6 (mkConst ``congrFun us) α (lam t β) f g r.proof a⟩
  | none, some s =>
    return some ⟨mkApp f s.rhs, mkApp6 (mkConst ``congrArg us) α β a s.rhs f s.proof⟩
  | none, none => return none

def binderCongr (visit : Visit) (e : Expr) : M (Option Rewrite) := do
  if e.isForall && !(← isProp e) then return none
  let α := e.bindingDomain!
  withLocalDecl (← mkFreshBinderNameForTactic e.bindingName!) e.binderInfo α fun x => do
    let a := e.bindingBody!.instantiate1 x
    let some r ← visit a | return none
    let pf ← mkLambdaFVars #[x] r.proof
    let body ← r.rhs.abstractM #[x]
    let rhsFn := lam e body
    let u ← getLevel α
    if e.isLambda then
      let β ← inferType a
      let c := mkConst ``funext [u, ← getLevel β]
      return some ⟨rhsFn, mkApp5 c α (← mkLambdaFVars #[x] β) e rhsFn pf⟩
    else
      let lhsFn := lam e e.bindingBody!
      let rhs := Expr.forallE e.bindingName! α body e.binderInfo
      let c := mkConst ``forall_congr [u]
      return some ⟨rhs, mkApp4 c α lhsFn rhsFn pf⟩

def visitCore (ctx : Context) (visit : Visit) (input : Expr) : M (Option Rewrite) := do
  let mut e := headNorm input
  if let some p := focus? ctx.toOps e then
    if let some step ← step? ctx p then
      return some (← useStep ctx visit e step)
    -- Open wrappers to see their true operator arguments (and which one to skip).
    e := p.root
  if e.isApp then
    let some r ← appCongr ctx visit e.appFn! e.appArg! | return none
    let r := { r with rhs := headNorm r.rhs }
    -- Revisit: e.g. a rewrite at a prefix may expose a new rule
    -- after putting the arguments back.
    if ctx.config.single then return some r
    return some (← trans e r (← visit r.rhs))
  else if ctx.config.under && (e.isLambda || e.isForall) then
    binderCongr visit e
  else return none

def visitCached (ctx : Context) (visit : Visit) (e : Expr) : M (Option Rewrite) :=
  withIncRecDepth do
    checkSystem "dy"
    unless ← might ctx e do return none
    let scope ← scopeId
    let key := (scope, e)
    match (← get).cache.get? key with
    | some .visiting => throwError "dy rewrite loop at {e}"
    | some (.done r) => return r
    | none => pure ()
    modify fun s => { s with cache := s.cache.insert key .visiting }
    let result ← visitCore ctx visit e
    modify fun s => { s with cache := s.cache.insert key (.done result) }
    -- In particular save that result lambdas are final, so we don't
    -- re-enter them with new local contexts.
    if let some r := result then
      let k := (scope, r.rhs)
      if !ctx.config.single && !(← get).cache.contains k then
        modify fun s => { s with cache := s.cache.insert k (.done none) }
    return result

def visit (ctx : Context) (fuel : Nat) (e : Expr) : M (Option Rewrite) :=
  match fuel with
  | 0 => throwError "dy recursion depth exceeded"
  | n+1 => visitCached ctx (visit ctx n) e

def rewrite (ctx : Context) (e : Expr) : MetaM (Option Rewrite × Array MVarId) := do
  let e ← instantiateMVars e
  let (r, s) ← (visit ctx 8192 e).run {}
  return (r, s.goals)

/-! ## Tactic syntax -/

open Lean.Parser.Tactic

syntax dyArg := ("-" noWs)? ident
syntax dyArgs := optConfig (&" only")? (" [" dyArg,* "]")?

def argsContext (args : TSyntax ``dyArgs) : TacticM Context := do
  let `(dyArgs| $cfg:optConfig $[only%$only]? $[[$args,*]]?) := args
    | throwUnsupportedSyntax
  let config ← elabConfig cfg
  let mut extra := #[]
  let mut excluded : NameSet := {}
  if let some args := args then
    for arg in args.getElems do
      let `(dyArg| $[-%$minus]? $id:ident) := arg | throwUnsupportedSyntax
      if minus.isSome then
        excluded := excluded.insert (← realizeGlobalConstNoOverloadWithInfo id)
      else if let some (.fvar h, []) ← resolveLocalName id.getId then
        discard <| Term.addTermInfo id (mkFVar h)
        extra := extra.push (.hyp h)
      else
        let name ← realizeGlobalConstNoOverloadWithInfo id
        extra := extra.push (.decl name)
  mkContext config extra excluded only.isSome

/-- Shared front-end. `discharge` gets the side goals only, and may leave goals. -/
def evalDy (args : TSyntax ``dyArgs) (loc : Option Ident := none)
    (conv : Bool := false) (discharge : TacticM Unit := pure ()) : TacticM Unit :=
  focus <| withMainContext do
    let g ← getMainGoal
    let ctx ← argsContext args
    let h? ← loc.mapM fun id => getFVarId id
    let e ← if let some h := h? then h.getType
            else if conv then Conv.getLhs else getMainTarget
    let (result?, goals) ← rewrite ctx e
    let some r := result?
      | if ctx.config.failIfUnchanged then throwError "dy made no progress"
        else return
    let hinted := mkExpectedPropHint r.proof (← mkEq e r.rhs)
    if let some h := h? then
      replaceMainGoal [(← g.replaceLocalDecl h r.rhs hinted).mvarId]
    else if conv then
      Conv.updateLhs r.rhs hinted
    else
      let g' ← g.replaceTargetEq r.rhs r.proof
      replaceMainGoal [g']
      if ctx.config.rfl then
        discard <| observing? (m := MetaM) <| withReducibleAndInstances g'.refl
    let main ← getUnsolvedGoals
    setGoals goals.toList
    if ctx.config.jet && !goals.isEmpty then discharge
    setGoals (main ++ (← getUnsolvedGoals))

/-- Rewrite derivatives. Like `dy` but with no default discharger. -/
syntax &"dy_core" dyArgs (" at " ident)? : tactic

elab_rules : tactic
  | `(tactic| dy_core $args:dyArgs $[at $h:ident]?) => evalDy args h

/-- Rewrite derivatives (conv mode), with no default discharger. -/
elab &"dy_core" args:dyArgs : conv => evalDy args (conv := true)

end Yamabe.Manifolds.Differentiate

end

end OAI
