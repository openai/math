module
public import OAI.NumberTheory.RankCircuits.NSA.ResidueLaw

public section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Filter

open Growth Scale

/-!
# `rtrop`

Variant of `trop` aiming to combine residue-field and hyperreal reasoning.
Fixes the solver field to the hyperreals. Translates comparisons of residues
to comparisons of their values, and adds a gap law (different residues
are not close) for each such comparison.
-/

namespace RTrop

variable {G : Scale}

theorem eq (x y : G.R) : (x = y) ↔ x.val = y.val := R.val_eq.symm
theorem le (x y : G.R) : (x ≤ y) ↔ x.val ≤ y.val := .rfl
theorem lt (x y : G.R) : (x < y) ↔ x.val < y.val := .rfl
theorem ge (x y : G.R) : (x ≥ y) ↔ y.val ≤ x.val := .rfl
theorem gt (x y : G.R) : (x > y) ↔ y.val < x.val := .rfl
theorem grow (g x y : G.R) :
    (x ≼ₐ[g] y) ↔ x.val ≼ₐ[g.val] y.val := .rfl

theorem val_nsmul (n : ℕ) (x : G.R) : (n • x).val = n • x.val := rfl

end RTrop

meta section
namespace RTrop
open Lean Meta Tropic

private def rewrite (e pf : Expr) (extra : List Expr := []) :
    MetaM (Option Parse.PropStep) := do
  let some (l,r) := (← inferType pf).iff? | return none
  unless ← withReducibleAndInstances (isDefEq l e) do return none
  return some ⟨r, pf, ← extra.mapM (fun h => return (← inferType h, h))⟩

private def asResidue? (t : Expr) : MetaM (Option Expr) := do
  let t ← withReducible (whnf t)
  return if t.isAppOfArity ``Scale.R 1 then some t.appArg! else none

def prop (_ : Parse.Config) (e : Expr) : MetaM (Option Parse.PropStep) := do
  let cmp (t x y : Expr) (pf : Name) : MetaM (Option Parse.PropStep) := do
    let some g ← asResidue? t | return none
    rewrite e (mkApp3 (mkConst pf) g x y) [mkApp3 (mkConst ``R.gap) g x y]
  match e.getAppFn.constName?, e.getAppArgs with
  | some ``Eq, #[t,x,y] =>
    if t.isConstOf ``Scale then rewrite e (mkApp2 (mkConst ``Scale.eq_def) x y)
    else cmp t x y ``RTrop.eq
  | some ``LE.le, #[t,_,x,y] => cmp t x y ``RTrop.le
  | some ``LT.lt, #[t,_,x,y] => cmp t x y ``RTrop.lt
  | some ``GE.ge, #[t,_,x,y] => cmp t x y ``RTrop.ge
  | some ``GT.gt, #[t,_,x,y] => cmp t x y ``RTrop.gt
  | some ``Grow, #[t,_,_,k,x,y] =>
    let some g ← asResidue? t | return none
    rewrite e (mkApp4 (mkConst ``RTrop.grow) g k x y)
  | _, _ => return none

private def valRules : Name → List Name
  | ``OfNat.ofNat => [``R.val_zero, ``R.val_one, ``R.val_ofNat]
  | ``Nat.cast => [``R.val_natCast]
  | ``Int.cast => [``R.val_intCast]
  | ``Rat.cast => [``R.val_ratCast]
  | ``HAdd.hAdd => [``R.val_add]
  | ``HMul.hMul => [``R.val_mul]
  | ``HSub.hSub => [``R.val_sub]
  | ``HDiv.hDiv => [``R.val_div]
  | ``Neg.neg => [``R.val_neg]
  | ``Inv.inv => [``R.val_inv]
  | ``HPow.hPow => [``R.val_pow, ``R.val_zpow]
  | ``Max.max => [``R.val_max]
  | ``Min.min => [``R.val_min]
  | ``abs => [``R.val_abs]
  | ``HSMul.hSMul => [``RTrop.val_nsmul]
  | ``Scale.ofReal => [``Scale.val_ofReal]
  | _ => []

private def rewriteVal? (g x : Expr) (n : Name) : MetaM (Option Expr) :=
  withNewMCtxDepth <| withReducibleAndInstances do
    let (ps,bis,eqn) ← forallMetaTelescope (← getConstInfo n).type
    let some (_,l,r) := eqn.eq? | return none
    unless l.isAppOfArity ``R.val 2 do return none
    unless ← isDefEq (l.getArg! 0) g do return none
    let a := l.appArg!.consumeMData
    unless a.getAppNumArgs == x.getAppNumArgs do return none
    unless ← isDefEq a.getAppFn x.getAppFn do return none
    for b in a.getAppArgs, y in x.getAppArgs do
      unless ← isDefEq b y do
        return none
    for p in ps, bi in bis do
      if bi.isInstImplicit then
        unless ← p.mvarId!.isAssigned do
          if let .some inst ← trySynthInstance (← instantiateMVars (← inferType p)) then
            discard <| isDefEq p inst
    let r ← instantiateMVars r
    if r.hasExprMVar then
      return none
    if ← hasAssignableMVar r then return none
    return some r

private def stepVal? (cfg : Parse.Config) (g x : Expr) : MetaM (Option Expr) := do
  if let some y ← Parse.step? cfg x then return mkApp2 (mkConst ``R.val) g y
  let some k := x.getAppFn.constName? | return none
  (valRules k).findSomeM? (rewriteVal? g x)

def scalar (cfg : Parse.Config) (e : Expr) : MetaM Parse.ScalarHookResult := do
  unless e.isAppOfArity ``R.val 2 do return {}
  let x := e.appArg!
  return { step? := ← stepVal? cfg (e.getArg! 0) x, pend := [x] }

def hook : Parse.Hook where
  scalar := scalar
  prop := prop
  arg x := do
    let some g ← asResidue? (← instantiateMVars (← inferType x)) | return x
    return mkApp2 (mkConst ``R.val) g x

end RTrop

open Lean Elab Tactic

/-- Variant of trop with fixed field ℝˢ, also understands residue comparisons. -/
scoped syntax (name := rtropTac) "rtrop" Lean.Parser.Tactic.optConfig
  (ppSpace &"only")? (" [" term,* "]")? : tactic

@[tactic rtropTac] def evalRTrop : Tactic := fun stx => do
  let `(tactic| rtrop $cfg:optConfig $[only%$onlyTk]? $[[$args,*]]?) := stx
    | throwUnsupportedSyntax
  Tropic.evalTropWith RTrop.hook
    (← `(tactic| trop $cfg:optConfig over (Hy Real) $[only%$onlyTk]? $[[$args,*]]?))

end

end OAI.NumberTheory.RankCircuits.NSA
