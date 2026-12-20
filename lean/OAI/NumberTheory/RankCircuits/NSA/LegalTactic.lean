/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.InternalLaw

public meta section
namespace OAI.NumberTheory.RankCircuits.NSA
open Lean Meta Elab
namespace LegalMeta


/-!
# Legality automation

Syntax-directed, committed choice. Goals become Plot/intermediate probe goals;
to prove a plot goal, match a rule for the pointwise expression (or an
application prefix thereof), recursively proving legality of arguments.
Function plots by introducing another probe. Also uses `AllLegal` on constants.
-/

initialize registerTraceClass `NSA.legal

inductive Key
  | const (n : Name)
  | var (id : FVarId)
  | forallE
  deriving BEq, Hashable, Inhabited

def getKey? (e : Expr) : Option Key :=
  match e.getAppFn.consumeMData with
  | .const n _ => some (.const n)
  | .fvar id => some (.var id)
  | .forallE .. => some .forallE
  | _ => none

def isLegal (t : Expr) : Bool := t.isAppOfArity ``Legal 4
def isPlot (t : Expr) : Bool := t.isAppOfArity ``Plot 5

structure Rule (α : Type) where
  head : α
  arity : Nat
  priority : Nat
  deriving Inhabited

abbrev Rules (α : Type) := PersistentHashMap Key (List (Rule α))

def ruleIndex? (type : Expr) : Option (Key × Nat) := do
  let t := type.getForallBody.consumeMData
  if isLegal t then
    let b := t.appArg!.getLambdaBody.consumeMData
    return (← getKey? b,b.getAppNumArgs)
  if isPlot t then
    let f := t.appArg!.consumeMData
    let b := if f.isLambda then f.bindingBody!.consumeMData else mkApp f (.bvar 0)
    return (← getKey? b,b.getAppNumArgs)
  none


def insertRule {α} (s : Rules α) (p : Key × Rule α) : Rules α :=
  let (k,r) := p
  let es := (s.find? k).getD []
  let (higher,lower) := es.span (·.priority > r.priority)
  s.insert k (higher ++ (r :: lower))

initialize ext : SimpleScopedEnvExtension (Key × Rule Name) (Rules Name) ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := insertRule
  }


initialize registerBuiltinAttribute {
  name := `legal
  descr := "rule for the legal tactic"
  add := fun n stx k => do
    ensureAttrDeclIsPublic `legal n k
    let some (key,arity) := ruleIndex? (← getConstInfo n).type |
      throwError "expected legality rule (result Legal or Plot with fixed head)"
    let p ← Attribute.Builtin.getPrio stx
    ext.add (key,⟨n,arity,p⟩) k
}


structure Frame where
  notes : MessageData := .nil
  rules : Rules Expr := {}
  cache : Std.HashMap (Expr × Expr) (Option Expr) := {}

abbrev M := StateT Frame MetaM
abbrev Solve := Expr → M Expr

def scopedFrame (x : M Expr) : M Expr := fun s => do
  let (p,_) ← x s
  return (p,s)

def addLocalRule (h : Expr) : M Unit := do
  if let some (k,n) := ruleIndex? (← instantiateMVars (← inferType h)) then
    modify fun s => { s with rules := insertRule s.rules (k,⟨h,n,0⟩) }

/-- Use plot hypotheses also as legal functions on probes. -/
def addHyp (h : Expr) : M Unit := do
  let t ← instantiateMVars (← inferType h)
  if isPlot t then
    if let some leg ← liftM (m := MetaM) <| observing? (mkAppM ``Plot.asLegal #[h]) then
      addLocalRule leg
  addLocalRule h

def expect (goal pf : Expr) : MetaM Unit := do
  let ty ← inferType pf
  unless ← isDefEq ty goal do
    throwError "legality type mismatch:{indentExpr ty}\nexpected:{indentExpr goal}"

/-- Point expression as body in a lambda, index has de Bruijn index 0. -/
partial def betaHead (e : Expr) : MetaM Expr := withIncRecDepth do
  let f := e.consumeMData.headBeta
  if f != e then betaHead f
  else
    let hd := f.getAppFn
    if hd.isMData then betaHead (mkAppN hd.consumeMData f.getAppArgs)
    else if let .letE _ _ v b _ := hd then betaHead (mkAppN (b.instantiate1 v) f.getAppArgs)
    else return f


def idxType (i : Expr) : Expr :=
  mkApp (mkConst ``Obj.El [Level.zero.succ.succ.succ]) (mkApp (mkConst ``Probe.obj) i)

def fam (i body : Expr) : Expr := mkLambda `i .default (idxType i) body

def point (f : Expr) : MetaM Expr := betaHead (mkApp f (.bvar 0))

/-- Open a lambda pattern against plots. -/
private partial def pattern (i : Expr) (body : Expr) (xs : Array Expr := #[]) :
    MetaM (Expr × Array Expr) := withIncRecDepth do
  let .lam _ t b _ := body.consumeMData | return (body,xs)
  let x ← mkFreshExprMVar (some <| mkForall `i .default (idxType i) t)
  pattern i (b.instantiate1 (mkApp x (.bvar 0))) (xs.push x)

/-- Try unifying arguments in syntactic order. -/
def unifyArgs (i pat tgt : Expr) : MetaM Bool :=
  withLocalDeclD `i (idxType i) fun x => do
    let p ← betaHead (pat.instantiate1 x)
    let t := tgt.instantiate1 x
    unless p.getAppNumArgs == t.getAppNumArgs do return false
    for a in p.getAppArgs, b in t.getAppArgs do
      unless ← isDefEq a b do return false
    isDefEq p.getAppFn t.getAppFn


structure Plan where
  start : Expr     -- proof for prefix (possibly unapplied for Legal patterns)
  sides : Array MVarId
  args : Array Expr -- applications to complete it

def note (msg : MessageData) : M Unit := do
  let msg ← addMessageContext msg
  modify (fun s => {s with notes := s.notes ++ msg})

def commitPlan (go : M (Option Plan)) : M (Option Plan) := fun s => do
  let state ← saveState
  let (p,s) ← go s
  if p.isNone then state.restore
  return (p,s)

def plan? (i body : Expr) (r : Rule Expr) : M (Option Plan) :=
  commitPlan <| withReducibleAndInstances do
    let (ps,bis,t) ← forallMetaTelescope (← inferType r.head)
    let t := t.consumeMData
    unless isLegal t || isPlot t do return none
    if isPlot t then unless ← isDefEq (t.getArg! 0) i do return none
    let (pat,xs) ← if isLegal t then pattern i t.appArg!
      else pure (mkApp t.appArg! (.bvar 0), #[])
    let args := body.getAppArgs
    let tgt := body.getBoundedAppFn (args.size - r.arity)
    unless ← unifyArgs i pat tgt do return none
    -- Resolve instance implicit parameters.
    for p in ps, bi in bis do
      if bi.isInstImplicit && !(← p.mvarId!.isAssigned) then
        let ty ← instantiateMVars (← inferType p)
        let .some inst ← trySynthInstance ty | do
          note m!"\nNote: instance not found ({r.head}):{indentExpr ty}"
          trace[NSA.legal] "instance not found ({r.head}):{indentExpr ty}"
          return none
        unless ← isDefEq p inst do return none


    for x in xs do
      unless ← x.mvarId!.isAssigned do
        -- Attempt synthesis, e.g. to support legality rules like
        -- Legal (fun (I : Obj) [Testable I] => @op I).
        let ty ← instantiateMVars (← inferType x)
        unless ← isProp ty do return none
        unless ← isClass? ty <&> Option.isSome do return none
        let .some inst ← trySynthInstance ty | do
          note m!"\nNote: instance not found ({r.head}):{indentExpr ty}"
          trace[NSA.legal] "instance not found ({r.head}):{indentExpr ty}"
          return none
        unless ← isDefEq x inst do return none
    let mut sides := #[]
    for p in ps do
      unless ← p.mvarId!.isAssigned do
        unless ← isProp (← inferType p) do
          trace[NSA.legal] "unassigned parameter ({r.head}): {p}"
          return none
        sides := sides.push p.mvarId!
    let h := mkAppN r.head ps
    let h := if isLegal t then mkApp h i else h
    return some {
      start := h, sides,
      args := xs ++ ((args.extract r.arity).map (fam i)) }

/-- Instantiate, requiring all solver-created metavariables resolved. -/
def freeze (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  if ← hasAssignableMVar e then
    throwError "unresolved parameters during legality:{indentExpr e}"
  if e.hasExprMVar then
    for m in ← getMVars e do
      if (← m.getDecl).depth ≥ (← getMCtx).depth then
        throwError "unresolved metavariable during legality: {mkMVar m}"
  return e

/-- Each side condition is a proposition parameter. -/
def side (solve : Solve) (id : MVarId) : M Unit := do
  unless ← id.isAssigned do
    let t ← freeze (← id.getType)
    let t := t.consumeMData
    if isLegal t || isPlot t then
      let pf ← freeze (← solve t)
      unless ← occursCheck id pf do throwError "cyclic legality side condition"
      id.checkNotAssigned `legal
      id.assign pf
    else id.assumption

def execute (solve : Solve) (p : Plan) : M Expr := do
  for id in p.sides do side solve id
  let mut h ← freeze p.start
  for x in p.args do
    let f ← mkAppM ``Plot.app #[h]
    let g := mkApp f (← freeze x)
    let t ← inferType g
    h := mkApp g (← solve t.bindingDomain!)
  return h


def plotFunAt (goal : Expr) : MetaM (Expr × Expr) := do
  let t ← mkConstWithFreshMVarLevels ``plot_fun
  let (ps,_,out) ← forallMetaTelescope (← inferType t)
  unless ← isDefEq out goal do
    throwError "cannot abstract legality goal:{indentExpr goal}"
  let argType ← freeze (← inferType ps.back!)
  return (← instantiateMVars (mkAppN t ps.pop),argType)

def abstractFun (solve : Solve) (goal : Expr) : M Expr := do
  let (f,argType) ← plotFunAt goal
  let arg ← forallBoundedTelescope argType (some 4) fun xs b =>
    scopedFrame do
      addHyp xs.back!
      mkLambdaFVars xs (← solve b)
  return mkApp f arg

/-- Unfold the definition of Legal. -/
def solveLegal (solve : Solve) (goal : Expr) : M Expr := do
  let some t ← delta? goal | throwError "expected Legal"
  forallBoundedTelescope t (some 1) fun xs b =>
    scopedFrame do mkLambdaFVars xs (← solve b)


def mapBody (i b : Expr) (f : Expr → MetaM Expr) : MetaM Expr :=
  withLocalDeclD `i (idxType i) fun x => do
    return (← f (b.instantiate1 x)).abstract #[x]

def canon (i b : Expr) : MetaM Expr := do
  let t ← betaHead b
  if t.getAppFn.isProj then
    return ← mapBody i t fun e => do
      if let .proj name idx s := e.getAppFn then
        if let some n := (getStructureInfo? (← getEnv) name).bind (·.getProjFn? idx) then
          let ty ← whnf (← inferType s)
          if ty.isAppOf name && (← getEnv).contains n then
            let p := mkApp (mkAppN (mkConst n ty.getAppFn.constLevels!) ty.getAppArgs) s
            return mkAppN p e.getAppArgs
      return e
  return t

def reduce (i b : Expr) : MetaM Expr := do
  let t ← mapBody i b fun e => do
    if let some d ← TransferMeta.unfolded? e then return d
    TransferMeta.weak e
  canon i t

def constant? (goal i x : Expr) : MetaM (Option Expr) :=
  observing? do
    let t ← inferType x
    let t := match ← TransferMeta.internalDataType? t with
    | some d => d.type
    | _ => t
    let h ← mkAppOptM ``legal_auto #[some t, none, none, none, some x]
    let pf := mkApp h i
    expect goal pf
    return pf


def isArrowGoal (i b : Expr) : MetaM Bool :=
  withLocalDeclD `i (idxType i) fun x => do
    return (← whnf (← inferType (b.instantiate1 x))).isForall

def solvePlot (solve : Solve) (goal i body : Expr) : M Expr := do
  if body == .bvar 0 then return mkApp (mkConst ``plot_id) i
  let u := goal.getAppFn.constLevels!.head!
  if (← normalizeLevel u).isZero then
    -- canonical law for proofs
    return mkApp3 (mkConst ``plot_proof) i (goal.getArg! 1) goal.appArg!
  if !body.hasLooseBVars then
    if let some pf ← constant? goal i body then return pf
  if body.isLambda then return ← abstractFun solve goal
  let n := body.getAppNumArgs
  if let some k := getKey? body then
    let mut eta := false
    for r in ((← get).rules.find? k).getD [] do
      if r.arity > n then eta := true
      else if let some p ← plan? i body r then
        trace[NSA.legal] "local rule {r.head}"
        return ← execute solve p
    for r in ((ext.getState (← getEnv)).find? k).getD [] do
      if (← getEnv).contains r.head then
        if r.arity > n then eta := true
        else if let some p ← plan? i body {r with head := ← mkConstWithFreshMVarLevels r.head} then
          trace[NSA.legal] "rule {r.head}"
          return ← execute solve p
    if eta && (← isArrowGoal i body) then return ← abstractFun solve goal
  let t ← reduce i body
  if t != body then return ← solve (mkApp goal.appFn! (fam i t))
  throwError "no legality rule for:{indentExpr goal}{(← get).notes}"


partial def run (goal : Expr) : M Expr :=
  fun s => withIncRecDepth <|
    withTraceNode `NSA.legal (fun _ => return m!"{goal}") (go s)
where
  go : M Expr := do
    Core.checkSystem "legal"
    let goal := (← instantiateMVars goal).consumeMData
    if isLegal goal then return ← solveLegal run goal
    unless isPlot goal do throwError "expected Legal or Plot:{indentExpr goal}"
    let i := goal.getArg! 0
    let body ← canon i (← point goal.appArg!)
    let key := (i,body)
    if let some pf? := (← get).cache[key]? then
      let some pf := pf? | throwError "cycle in legality rules:{indentExpr goal}"
      expect goal pf
      return pf
    modify fun s => { s with cache := s.cache.insert key none }
    let norm := mkApp goal.appFn! (fam i body)
    let notes := (← get).notes
    let pf ← solvePlot run norm i body
    expect goal pf
    modify fun s => { s with notes, cache := s.cache.insert key (some pf) }
    return pf

def prove (goal : Expr) : MetaM Expr := withNewMCtxDepth do
  let go : M Expr := do
    for d in ← getLCtx do
      unless d.isImplementationDetail do addHyp d.toExpr
    run goal
  let (pf,_) ← go {}
  let pf ← freeze pf
  TransferMeta.validate pf
  expect goal pf
  return pf


end LegalMeta

/-- Prove legality by registered rules. Use `set_option trace.NSA.legal true`
to see rule applications. -/
scoped syntax (name := legalTac) &"legal" : tactic

open Lean Meta Elab Tactic

@[tactic legalTac] def evalLegal : Tactic := fun _ =>
  liftMetaTactic fun g => g.withContext do
    g.checkNotAssigned `legal
    g.assign (← LegalMeta.prove (← instantiateMVars (← g.getType)))
    return []

end OAI.NumberTheory.RankCircuits.NSA


namespace OAI.NumberTheory.RankCircuits.NSA
open Lean Meta Elab Tactic

namespace LegalMeta

def mkPlot (i f : Expr) : MetaM Expr :=
  mkAppOptM ``Plot #[some i, none, none, none, some f]

/-- Build flat premise: at a single probe, introduce n plots. -/
def flat (i : Expr) (body : Expr) (n : Nat) : MetaM Expr :=
  match n with
  | 0 => mkPlot i (fam i body)
  | n+1 => withIncRecDepth do
    let dom ← mapBody i body fun e => do
      let .forallE _ d .. ← whnf (← inferType e) | throwError "too many legal_intro variables"
      return d
    withLocalDeclD `x (mkForall `i .default (idxType i) dom) fun x => do
      let hx ← mkPlot i x
      let b ← betaHead (mkApp body (mkApp x (.bvar 0)))
      mkForallFVars #[x] (mkForall `hx .default hx (← flat i b n))

/-- Prove nested goal from flat premise. `hs` collects plots at current probe. -/
def nest (goal premise : Expr) (hs : Array Expr) (n : Nat) : MetaM Expr :=
  match n with
  | 0 => do
    hs.foldlM (init := mkApp premise (goal.getArg! 0)) fun f h => do
      return mkApp2 f (← instantiateMVars (← inferType h)).appArg! h
  | n+1 => withIncRecDepth do
    let (f,argType) ← plotFunAt goal
    let arg ← forallBoundedTelescope argType (some 4) fun xs b => do
      let hs ← hs.mapM fun h => mkAppM ``Plot.reindex #[h,xs[1]!]
      mkLambdaFVars xs (← nest b premise (hs.push xs.back!) n)
    return mkApp f arg


def introRule (goal : Expr) (n : Nat) : MetaM (Expr × Expr) := do
  unless isLegal goal do throwError "expected Legal"
  let premise ← withLocalDeclD `I (mkConst ``Probe) fun i => do
    mkForallFVars #[i] (← flat i goal.appArg! n)
  let some t ← delta? goal | throwError "expected Legal"
  let proof ← withLocalDeclD `h premise fun h =>
    forallBoundedTelescope t (some 1) fun xs b => do
      mkLambdaFVars (#[h] ++ xs) (← nest b h #[] n)
  return (proof,premise)

def legalIntro (g : MVarId) (names : Array Name) : MetaM MVarId :=
  g.withContext do
  g.checkNotAssigned `legal_intro
  unless names.size % 2 == 1 do throwError "give probe name and pairs of names"
  let goal := (← instantiateMVars (← g.getType)).consumeMData
  let (rule,premise) ← withNewMCtxDepth do
    let (rule,premise) ← introRule goal (names.size / 2)
    let rule ← freeze rule
    TransferMeta.validate rule
    return (rule, ← freeze premise)
  let x ← mkFreshExprSyntheticOpaqueMVar premise (← g.getTag)
  g.assign (mkApp rule x)
  return (← x.mvarId!.introN names.size names.toList).2

end LegalMeta

/-- To prove legality, introduce plots on a probe. Give the name of the probe,
and names for variables and plot hypotheses (two names per variable). -/
scoped syntax (name := legalIntroTac) &"legal_intro" (ppSpace colGt ident)+ : tactic

@[tactic legalIntroTac] def evalLegalIntro : Tactic := fun stx =>
  liftMetaTactic fun g => return [← LegalMeta.legalIntro g (stx[1].getArgs.map (·.getId))]

end OAI.NumberTheory.RankCircuits.NSA
