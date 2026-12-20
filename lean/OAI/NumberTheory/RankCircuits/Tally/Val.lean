module

public import OAI.NumberTheory.RankCircuits.Tally.ValBounds

public meta section

namespace OAI.NumberTheory.RankCircuits.Tally

open Lean Meta Elab Tactic
open Parser.Tactic (optConfig)
open NSA Growth Engine

/-- Like `focus_sum`, for asymptotic relations on residue values. -/
scoped syntax (name := vfocusTac) &"vfocus_sum" optConfig (ppSpace "[" term "]")? : tactic

/-- Like `summed`, for asymptotic relations on residue values. -/
scoped syntax:max (name := vsummedTerm) "vsummed[" term "] " term:max : term

namespace Val

structure Build where
  /-- First residue scale seen, if any. -/
  scale? : Option Expr
  run : Expr → MetaM Expr
  deriving Inhabited

def field (g : Expr) : Expr := mkApp (mkConst ``NSA.Scale.R) g

def number (k : Nat) : Build := ⟨none,fun g => mkNumeral (field g) k⟩

def Build.unary (n : Name) (x : Build) : Build :=
  ⟨x.scale?,fun g => do mkAppM n #[← x.run g]⟩

def Build.binary (n : Name) (x y : Build) : Build :=
  ⟨x.scale? <|> y.scale?,fun g => do mkAppM n #[← x.run g, ← y.run g]⟩

/-- Recover a residue expression realizing the given value. -/
partial def recover (e : Expr) : MetaM Build := withIncRecDepth do
  let e ← Engine.head e
  let n := e.getAppFn.constName?.getD .anonymous
  if e.isAppOfArity ``NSA.Scale.R.val 2 then
    return ⟨some (e.getArg! 0),fun g => do
      unless ← Engine.hasType e.appArg! (field g) do
        throwError "value at different residue scale:{indentExpr e}"
      return e.appArg!⟩
  if e.isAppOfArity ``OfNat.ofNat 3 then
    if let some k := (e.getArg! 1).rawNatLit? then return number k
  if n == ``NSA.std && e.isApp then
    return ⟨none, fun g => mkAppM ``NSA.Scale.ofReal #[g,e.appArg!]⟩
  if [``Nat.cast,``Int.cast,``Rat.cast].contains n && e.isApp then
    return ⟨none, fun g => mkAppOptM n #[some (field g),none,some e.appArg!]⟩
  if [``Neg.neg,``Inv.inv,``abs].contains n && e.isApp then
    return .unary n (← recover e.appArg!)
  if let .app (.app _ x) y := e then
    if [``HAdd.hAdd,``HSub.hSub,``HMul.hMul,``HDiv.hDiv,
        ``Min.min,``Max.max].contains n then
      return .binary n (← recover x) (← recover y)
    if n == ``HPow.hPow then
      let b ← recover x
      return ⟨b.scale?,fun g => do mkAppM n #[← b.run g,y]⟩
  throwError "cannot recover a residue for:{indentExpr e}"

def rebuild (r : Name) (extra : Array Expr) (x y : Build) : MetaM Rel := do
  let some g := x.scale? <|> y.scale?
    | throwError "need a residue coercion to infer residue field"
  let lhs ← x.run g
  let rhs ← y.run g
  let args := #[g] ++ extra ++ #[lhs,rhs]
  let e ← settled (← mkAppOptM r (args.map some))
  return ⟨e.appFn!.appFn!,e.appFn!.appArg!,e.appArg!⟩

partial def valueRel (p : Expr) : MetaM Rel := withIncRecDepth do
  let p ← Engine.head p
  if p.isAppOf ``NSA.Scale.Mod || p.isAppOf ``NSA.Scale.Tiny then
    if let some p' ← withTransparency .default <| delta? p then return ← valueRel p'
  let .app (.app (.app _ s) x) y := p
    | throwError "expected asymptotic relation"
  if p.isAppOf ``AlmostLE then
    return ← rebuild ``vale #[s] (← recover x) (← recover y)
  if p.isAppOf ``AlmostEq then
    return ← rebuild ``vaeq #[s] (← recover x) (← recover y)
  if p.isAppOf ``Grow then
    return ← rebuild ``vgrow #[s,y] (← recover x) (number 0)
  if p.isAppOf ``Much && numeral y 1 then
    return ← rebuild ``vtiny #[s] (← recover x) (number 0)
  throwError "expected supported asymptotic relation"

/-- Check agreement with the original relation via definitional equality. -/
def parse (p : Expr) : MetaM Rel := do
  let p ← settled p
  let r ← valueRel p
  unless ← withTransparency .default <| isDefEq p (mkApp2 r.R r.lhs r.rhs) do
    throwError "residue values don't match:{indentExpr p}"
  return r

def present (p : Expr) : MetaM Expr :=
  deltaExpand p fun n => [``vale,``vaeq,``vgrow,``vtiny].contains n

@[tactic vfocusTac]
def evalVFocus : Tactic
  | `(tactic| vfocus_sum $config:optConfig $[[$op:term]]?) =>
    withMainContext do
      let c ← elabConfig config
      let g ← getMainGoal
      let r ← parse (← g.getType)
      let s ← r.getScalars
      let o ← op.mapM fun stx => elabOp stx s
      let (imp,sides) ← Engine.run s c (Engine.focus r.R r.lhs r.rhs o)
      let p ← mkFreshExprSyntheticOpaqueMVar (← present imp.premise) (← g.getTag)
      g.checkNotAssigned `vfocus_sum
      g.assign (mkApp imp.rule p)
      commitGoals c p.mvarId! sides
  | _ => throwUnsupportedSyntax

def pointwise (p : Expr) : MetaM (Expr × Rel × Bool) := do
  let some (i,r,a) ← parsePremise? p
    | throwError "expected pointwise relation:{indentExpr p}"
  withLocalDeclD `i i fun index => do
    let t ← parse ((mkApp2 r.R r.lhs r.rhs).instantiate1 index)
    let r' := t.R.abstract #[index]
    if r'.hasLooseBVars then throwError "relation depends on index"
    return (i, ⟨r', t.lhs.abstract #[index], t.rhs.abstract #[index]⟩, a)

@[term_elab vsummedTerm]
def elabVSummed : Term.TermElab
  | `(vsummed[$op] $p), _ => do
    let h ← completeTerm p
    let type ← settled (← inferType h)
    let (i,r,along) ← pointwise type
    let s ← r.getScalars
    let o ← elabOp op s (some i)
    let full := if (← Engine.head type).isAppOf ``Filter.Eventually then none else some false
    let (imp,sides) ← Engine.run s {} do
      let t ← loadOp o
      unless ← withTransparency .default <| isDefEq i t.i do
        throwError "vsummed: operator index mismatch"
      ascend t r.R (← t.selfCert r.lhs) (← t.selfCert r.rhs) along full
    unless ← withTransparency .default <| isDefEq type imp.premise do
      throwError "vsummed: expected proof of{indentExpr imp.premise}\ngot{indentExpr type}"
    solveSides sides
    return mkExpectedPropHint (mkApp imp.rule h) (← present imp.conclusion)
  | _, _ => throwUnsupportedSyntax

end Val
end OAI.NumberTheory.RankCircuits.Tally
