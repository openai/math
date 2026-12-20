module
public import OAI.NumberTheory.RankCircuits.XL.Silk.Formula
public meta import Lean.Meta.Check
public meta import Lean.Elab.Tactic.ElabTerm

/-!
# The silk tactic

Untrusted proof-producing tactic for the Silk dictionary.

-/

public section
namespace OAI.NumberTheory.RankCircuits.XL.Silk.Weave

section
variable {F : Type*} [Field F] (A B C D E : Span F)

lemma flipProd (h : A ≤ B*C) : A ≤ C*B := by rw [mul_comm]; exact h

lemma rotateProd (h : A ≤ B*C) (g : B ≤ D*E) : A ≤ D * (E*C) := by
  rw [← mul_assoc]
  exact le_trans h (mul_le_mul_left g _)

end
meta section
open Lean Meta Elab Tactic

initialize registerTraceClass `silk
initialize registerTraceClass `silk.model

private def orientations (e : Edge) : Asm (Array Edge) := do
  if e.d == e.e then return #[e]
  let ns := (← get).layout.nodes
  let pr ← app ``flipProd #[ns[e.k]!,ns[e.d]!,ns[e.e]!,e.pr]
  return #[e, ⟨e.k,e.e,e.d,pr⟩]

/-- Insert single rotations as hints along adjacent product rules. -/
private def extra : Asm Unit := do
  let edges ← (← get).layout.rules.prod.flatMapM orientations
  for a in edges do
    for b in edges do
      if a.d == b.k then
        let k ← getNode a.k
        let x ← getNode b.k
        let c ← getNode a.e
        let d ← getNode b.d
        let e ← getNode b.e
        mulRule k d (← sMul e c)
          (← app ``rotateProd #[k.val,x.val,c.val,d.val,e.val,a.pr,b.pr])

structure Input where
  type : Expr
  val : Expr
  explicit : Bool

private def fiberIn (t : Expr) : Option Fiber := do
  let e ← t.find? fun
    | z@(.app (.app (.const n [_]) _) _) =>
      (n == ``Span || n == ``Box || n == ``Over || n == ``Pocket || n == ``UnitAt ||
        n == ``PrimeAt || n == ``Local || n == ``Safe || n == ``MaxAt || n == ``Noeth) &&
        !z.hasLooseBVars
    | _ => false
  if let .app (.app (.const _ [u]) f) i := e then some ⟨u,f,i⟩
  else none

private def findFiber (type? : Option Expr) (goal : Expr) (ins : Array Input) : MetaM Fiber := do
  if let some f := type? then
    let u ← getDecLevel f
    let i ← synthInstance (mkApp (mkConst ``Field [u]) f)
    return ⟨u,f,i⟩
  if let some f := fiberIn goal then return f
  for i in ins do
    if let some f := fiberIn i.type then return f
    if i.explicit && i.type.isProp then
      if let some f := fiberIn i.val then return f
  throwError "silk: could not infer ambient field. Try silk (F := ...)"

private def prepare (goal neg : Expr) (ins : Array Input) (bang rot : Bool) : Asm Unit := do
  start
  Weave.assert (← formula goal).neg neg
  for i in ins do
    if ← isProp i.type then
      Weave.assert (← formula i.type) i.val
    else if i.explicit then
      if ← isSpan i.type then
        discard <| readSpan i.val
      else if ← isField i.type then
        discard <| readEl i.val
      else if i.type.isProp then
        discard <| formula i.val
      else throwError "silk: unexpected hint type {i.type}"
  finish bang
  if rot then extra

/-- `rows` output index; list formal reachability edges on failure. -/
private def explain (p : Problem) (rows : Array Nat) : MetaM Unit := do
  if ← isTracingEnabledFor `silk.model then
    for i in [:p.g.n] do
      let mut above := #[]
      for j in [:p.g.n] do
        if i != j && p.g.has rows i 1 j then above := above.push j
      trace[silk.model] "{i}: {p.nodes[i]!} ≤ {above}"

private def run (f : Fiber) (goal : Expr) (ins : Array Input) (bang rot : Bool) :
    MetaM Expr :=
  withReducibleAndInstances do
    withLocalDeclD `ng (mkNot goal) fun ng => do
      let (_,s) ← (prepare goal ng ins bang rot f).run {}
      let p := s.problem f
      trace[silk] "Ambient: {f.F}, {p.g.n} nodes, {p.vars.size} variables, {p.clauses.size} clauses"
      match ← solve p with
      | .proved pr => return discharge goal true (pr.abstract #[ng])
      | .model rows _ =>
        explain p rows
        throwError "silk did not succeed (set_option trace.silk.model true for diagnostics)"

private def readArg (stx : Syntax) : TacticM Expr := do
  let v ← instantiateMVars (← elabTermEnsuringType stx none)
  if v.hasExprMVar then throwErrorAt stx "unresolved metavariables"
  return v

private def tactic (f? : Option Syntax) (only : Bool) (args : Array Syntax) (bang rot : Bool) :
    TacticM Unit := withMainContext do
  let g ← getMainGoal
  let type? ← f?.mapM readArg
  let vs ← args.mapM readArg
  g.checkNotAssigned `silk
  let pr ← withNewMCtxDepth do
    let goal ← instantiateMVars (← g.getType)
    unless ← isProp goal do throwError "silk: goal not a proposition"
    let mut ins := #[]
    for v in vs do
      ins := ins.push ⟨← instantiateMVars (← inferType v), v, true⟩
    unless only do
      for d in ← getLCtx do
        unless d.isImplementationDetail do
          ins := ins.push ⟨← instantiateMVars d.type,d.toExpr,false⟩
    let f ← findFiber type? goal ins
    let pr ← run f goal ins bang rot
    withTransparency .all do
      check pr
      unless ← isDefEq (← inferType pr) goal do throwError "silk: final mismatch"
    return pr
  unless ← g.checkedAssign pr do throwError "silk: could not close"
  replaceMainGoal []

syntax (name := silk) &"silk" (" +" &"rotate")? (" (" &"F" " := " term ")")?
  (&" only")? (" [" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| silk $[+rotate%$rot]? $[(F := $f)]? $[only%$on]? $[[$args,*]]?) =>
    tactic (f.map TSyntax.raw) on.isSome
      ((args.map fun a => a.getElems.map TSyntax.raw).getD #[]) false rot.isSome

syntax (name := silkBang) &"silk!" (" +" &"rotate")? (" (" &"F" " := " term ")")?
  (&" only")? (" [" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| silk! $[+rotate%$rot]? $[(F := $f)]? $[only%$on]? $[[$args,*]]?) =>
    tactic (f.map TSyntax.raw) on.isSome
      ((args.map fun a => a.getElems.map TSyntax.raw).getD #[]) true rot.isSome

end
end OAI.NumberTheory.RankCircuits.XL.Silk.Weave
