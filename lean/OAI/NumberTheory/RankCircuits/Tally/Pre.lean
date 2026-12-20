module

public import OAI.NumberTheory.RankCircuits.Tally.Tactic

/-!
# Tally preprocessing for arithmetic solvers

Generic deep(er) sum atomization, with sparse side conditions.
-/

public meta section

namespace OAI.NumberTheory.RankCircuits.Tally.Engine.Pre

open Lean Meta

/-- Tally-specific options; e.g. mixed into `tally_cash`. -/
structure Options where
  /-- Distribute products in summands. Disable for just linearity. -/
  products : Bool := true
  /-- With `products`, also expand squares in summands. -/
  square : Bool := true
  /-- With `products`, also sort monomial factors in summands. -/
  sort : Bool := true
  /-- Assume mass 1. -/
  prob : Bool := false
  /-- Return used tally side conditions as goals. -/
  side : Bool := false

def Options.tally (opts : Options) : Engine.Config :=
  { prob := opts.prob, expand := opts.products, square := opts.square, sort := opts.sort }

/-- Basic head-normalization for reaching summands under aliases. -/
structure Reveal where
  zetaDelta : Bool := false
  unfold : NameSet := {}

partial def Reveal.head (r : Reveal) (e : Expr) : MetaM Expr := withIncRecDepth do
  let e ← Engine.head e
  match e.getAppFn with
  | .const c .. =>
    if r.unfold.contains c then
      if let some d ← delta? e then return ← r.head (← settled d)
    return e
  | .fvar x =>
    if r.zetaDelta || r.unfold.contains x.name then
      if let some v := (← x.getDecl).value? then
        return ← r.head (mkAppN (← settled v) e.getAppArgs)
    return e
  | _ => return e

/-!
Deep traversal reusing the engine's `atomizeSum` (thus same local polynomial
expansion/linearity/validity). Use a separate engine run; `atom` cache is
for this traversal alone. Here sums at different fields may be nested.
Default root `Scalars` is never used; change reader `s` to a field per
operator lookup and `atomizeSum` call. Lookup cache includes field.
Expansion/linearity caches in `atomizeSum` are scoped to the summand binder
(unique per call).
-/

def field? (K : Expr) : M (Option Scalars) :=
  memo State.fields (fun st v => { st with fields := v }) K do
    let some u := (← getLevel K).normalize.dec | return none
    let .some _ ← trySynthInstance (mkApp (mkConst ``Field [u]) K) | return none
    return some (← Scalars.load K)

def pf (α : Expr) (u : Level) (w : Rewrite) : Expr :=
  w.pf?.getD (mkApp2 (mkConst ``Eq.refl [u]) α w.start)

/-- Application congruence for a nondependent binder. -/
def viaApp (α β : Expr) (f x : Rewrite) : MetaM Rewrite := do
  let mut pr? := none
  if f.pf?.isSome || x.pf?.isSome then
    let u ← getLevel α
    let v ← getLevel β
    match f.pf?, x.pf? with
    | some h, some k => pr? := some (mkAppN (mkConst ``congr [u,v])
        #[α,β,f.start,f.stop,x.start,x.stop,h,k])
    | none, some k => pr? := some (mkAppN (mkConst ``congrArg [u,v])
        #[α,β,x.start,x.stop,f.start,k])
    | some h, none => pr? := some (mkAppN (mkConst ``congrFun [u,v])
        #[α,fn α β,f.start,f.stop,h,x.start])
    | _, _ => pure ()
  return ⟨mkApp f.start x.start, mkApp f.stop x.stop, pr?⟩

def viaImp (p q : Rewrite) : Rewrite :=
  let k := mkSort 0
  let u := Level.zero.succ
  let pr? :=
    if p.pf?.isSome || q.pf?.isSome then
      let f := fn k (fn k (arr (.bvar 1) (.bvar 1))) -- λ a b, a → b
      some (mkAppN (mkConst ``congrArg₂ [u,u,u])
        #[k,k,k,f,p.start,p.stop,q.start,q.stop,pf k u p,pf k u q])
    else none
  ⟨arr p.start q.start, arr p.stop q.stop, pr?⟩

/-- Walk backward into explicit arguments while nondependent. -/
partial def visitArgs (recur : Expr → M Rewrite) (e : Expr) : M Rewrite :=
  descend do
    let .app f x := e | return .rfl e
    let type ← withReducibleAndInstances <| whnf (← inferType f)
    let .forallE _ α β .default ← settled type | return .rfl e
    if β.hasLooseBVars then return .rfl e
    viaApp α β (← visitArgs recur f) (← recur x)

partial def visit (r : Reveal) (e : Expr) : M Rewrite :=
  memo State.atom (fun st v => { st with atom := v }) e do
    if ← isProp e then
      let e ← r.head e
      if let some (p,q) := e.arrow? then
        if (← isProp p) && (← isProp q) then
          return viaImp (← visit r p) (← visit r q)
      visitArgs (visit r) e
    else
      let k ← settled (← inferType e)
      let some s ← field? k | return .rfl e
      let e ← r.head e
      withReader (fun ctx => { ctx with s }) do
        if let .app op f := e then
          if let some t ← loadOp? op then return ← atomizeSum (visit r) t f
        visitArgs (visit r) e

initialize registerTraceClass `tally.pre

structure Packet where
  seen : ExprSet := {}
  facts : Array (Expr × Expr) := #[]
  hints : Array Expr := #[]

/-- Split conjunctions in positive facts; rewrite each fact independently,
so `sparse` can omit unused validity obligations. -/
partial def addFact (r : Reveal) (out : Packet) (p h : Expr) : M Packet :=
  descend do
    if out.seen.contains p then return out
    let out := { out with seen := out.seen.insert p }
    let p' ← r.head p
    if p'.isAppOfArity ``And 2 then
      let out ← addFact r out p'.appFn!.appArg! (.proj ``And 0 h)
      addFact r out p'.appArg! (.proj ``And 1 h)
    else
      let w ← visit r p
      return { out with facts := out.facts.push (w.stop, w.castProof h) }

def collect (r : Reveal) (args : Array Expr) (auto : Bool) : M Packet := do
  let mut out := {}
  for a in args do
    let a ← settled a
    let t ← settled (← inferType a)
    if ← isProp t then
      out ← addFact r out t a
    else
      out := { out with hints := out.hints.push (← visit r a).stop }
  if auto then
    for d in ← getLCtx do
      if !d.isImplementationDetail then
        let t ← instantiateMVars d.type
        if !t.hasExprMVar && (← isProp t) then
          out ← addFact r out t d.toExpr
  return out

/-- Given rewritten goal and inputs, returns fully elaborated proof
(no expression metavariables). -/
abbrev Solver := Expr → Array Expr → MetaM Expr

/-- Call solver with facts as fresh variables. Solver must not assign
outer metavariables (use `withNewMCtxDepth`).
-/
def Packet.call (p : Packet) (solver : Solver) (goal : Expr) : MetaM Expr := do
  trace[tally.pre] "goal:{indentExpr goal}"
  let mut lctx ← getLCtx
  let mut args := #[]
  let mut proofs : Std.HashMap FVarId Expr := {}
  for (t,h) in p.facts do
    trace[tally.pre] "fact:{indentExpr t}"
    let x ← mkFreshFVarId
    lctx := lctx.mkLocalDecl x `fact t
    args := args.push (.fvar x)
    proofs := proofs.insert x h
  for e in p.hints do trace[tally.pre] "hint:{indentExpr e}"
  let pf ← withLCtx lctx (← getLocalInstances) (solver goal (args ++ p.hints))
  if pf.hasExprMVar then throwError "tally: unexpected metavariables in solver proof"
  let mctx ← getMCtx
  if (pf.findLevelMVar? fun u => (mctx.findLevelDecl? u).isNone).isSome then
    throwError "tally: dangling universe metavariable in solver proof"
  return pf.replace fun e =>
    if let .fvar x := e then proofs[x]? else none

/-- Keep side goals used in the proof. Here side metavars are
direct proof arguments; no dependencies among them. -/
def sparse (sides : Array MVarId) (pf : Expr) : MetaM (Array MVarId) := do
  let used := Std.HashSet.ofArray (← getMVars pf)
  let out := sides.filter used.contains
  if out.size != used.size then throwError "unexpected metavariables after tally"
  return out

/-- Tally preprocessing and solver call, returning used tally side goals.
Solver must not assign outer metavariables. -/
def proveMeta (solver : Solver) (opts : Options) (r : Reveal) (goal : Expr)
    (args : Array Expr) (auto : Bool) : MetaM (Expr × Array MVarId) := do
  let goal ← settled goal
  unless ← isProp goal do throwError "tally: expected a proposition"
  let ((p,w),sides) ← run default opts.tally do
    return (← collect r args auto, ← visit r goal)
  let h ← p.call solver w.stop
  let pf :=
    if let some e := w.pf? then
      mkApp4 (mkConst ``Eq.mpr [Level.zero]) goal w.stop e h
    else h
  return (pf, ← sparse sides pf)

open Elab Tactic

def finish (g : MVarId) (solver : Solver) (opts : Options) (r : Reveal)
    (facts : Array Term) (auto : Bool) : TacticM Unit := do
  let args ← facts.mapM fun stx => completeTerm stx
  let (pf,sides) ← proveMeta solver opts r (← g.getType) args auto
  unless opts.side do solveSides sides
  g.checkNotAssigned `tally
  unless ← occursCheck g pf do throwError "tally: occurs check"
  g.assign pf
  replaceMainGoal (if opts.side then sides.toList else [])

def elabField (k : Term) : TacticM Expr :=
  Term.withoutErrToSorry do
    settled (← Term.withSynthesize (Term.elabType k))

end OAI.NumberTheory.RankCircuits.Tally.Engine.Pre
