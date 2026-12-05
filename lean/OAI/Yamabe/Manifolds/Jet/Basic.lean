module

public import OAI.Yamabe.Manifolds.Space.Basic
public import OAI.Yamabe.Manifolds.Jet.Engine

namespace OAI

/-!
# Jet tactic

 This file equips the generic engine with strategies for
smoothness SmoothWithin. We automate composition and weakening (regularity and set).
-/

namespace Yamabe.Manifolds.Jet

public section

open Set Filter Topology

/-- Introduction into function spaces; eta-expanded conclusion to ensure
this rule only matches lambda bodies. -/
@[jet 2]
theorem pi_rule {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, TopologicalSpace (V i)] [∀ i, Space (V i)]
    {X : Type*} [TopologicalSpace X] [Space X]
    {g : X → ∀ i, V i} {n : ℕ∞} {s : Set X} {x : X}
    (hg : ∀ i, SmoothWithin n (fun z => g z i) s x) :
    SmoothWithin n (fun z i => g z i) s x :=
  SmoothWithin.pi hg

@[jet 1]
theorem eval_rule {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, TopologicalSpace (V i)] [∀ i, Space (V i)]
    {X : Type*} [TopologicalSpace X] [Space X]
    {g : X → ∀ i, V i} {n : ℕ∞} {s : Set X} {x : X}
    (hg : SmoothWithin n g s x) (i : ι) :
    SmoothWithin n (fun z => g z i) s x :=
  hg.apply i

theorem top_bound (n : ℕ∞) : n ≤ ⊤ := le_top

meta section
open Lean Meta Engine

namespace SmoothWithinRules

structure Spc where
  u : Level
  type : Expr
  top : Expr
  spc : Expr

structure View where
  X : Spc
  Y : Spc
  n : Expr
  f : Expr
  body : Expr
  s : Expr
  x : Expr

def view? (p : Pattern) : Option View := do
  guard (p.pred == ``SmoothWithin && p.spec.fnIdx == 7 && p.spec.arity == 1)
  let [u,v] := p.head.constLevels! | none
  let #[X,Y,tx,ty,sx,sy,n,f,s,x] := p.args | none
  return ⟨⟨u,X,tx,sx⟩,⟨v,Y,ty,sy⟩,n,f,p.body,s,x⟩

def both (X Y : Spc) := #[X.type, Y.type, X.top, Y.top, X.spc, Y.spc]

def Spc.args (X : Spc) := #[X.type, X.top, X.spc]

def unifyType (X Y : Spc) : MetaM Unit := do
  unify X.type Y.type
  unless X.u == Y.u || (← isLevelDefEq X.u Y.u) do throwError "universe mismatch"

def unifySpaces (X Y : Spc) : MetaM Unit := do
  for (a,b) in [(X.top,Y.top), (X.spc,Y.spc)] do
    if a.hasExprMVar && !a.isMVar then
      if let some m ← getStuckMVar? a then
        discard <| Meta.synthPending m
    unify a b

def fast (p : Pattern) : Option (MetaM Expr) := do
  let t ← view? p
  if !t.body.hasLooseBVars then
    return pure <| mkAppN (mkConst ``smoothWithin_const [t.X.u,t.Y.u])
      (both t.X t.Y ++ #[t.n,t.s,t.x,t.body])
  if t.body.isBVar then
    return do
      unifyType t.X t.Y
      unifySpaces t.X t.Y
      return mkAppN (mkConst ``smoothWithin_id [t.X.u])
        (t.X.args ++ #[t.n,t.s,t.x])
  none

def fillOne (e : Expr) : MetaM Expr := do
  let .forallE _ t _ _ ← inferType e | throwError "expected function"
  return mkApp e (← mkFreshExprMVar t)

/-- Weaken regularity of the matched rule. -/
def weaken (p : View) (n proof : Expr) : MetaM Expr := do
  let app := mkAppN (mkConst ``SmoothWithin.of_le [p.X.u,p.Y.u])
    (both p.X p.Y ++ #[p.n,n,p.f,p.s,p.x,proof])
  let h := mkApp (mkConst ``top_bound) n
  -- Test if rule level is ∞.
  let .forallE _ _ result _ := (← getConstInfo ``top_bound).type
    | throwError "invalid top_bound"
  let top := (result.instantiate1 n).appArg!
  if ← isDefEq p.n top then return mkApp app h
  fillOne app

def univ (X : Spc) := mkApp (mkConst ``Set.univ [X.u]) X.type

/-- Finish inference and obtain proof (possibly weakened).
Most instances needed in SmoothWithin follow from simple metavariable matching.
Some diamonds require synthesizing missing instances before final unification. -/
def finish (t p : View) (r : OpenRule) (inputs : Bool) : MetaM Expr := do
  let same ← isDefEq p.n t.n
  let check := do
    if inputs then unifySpaces p.X t.X
    unifySpaces p.Y t.Y
  let proof ← match ← attempt? check with
    | some _ => r.finish
    | none =>
      let proof ← r.finish
      check
      pure proof
  if same then return proof
  weaken p t.n proof

def direct (t p : View) (r : OpenRule) : MetaM Expr := do
  unifyType p.X t.X
  withLocalDeclD `z t.X.type fun z => matchFocus p.body t.body #[z]
  unifyType p.Y t.Y
  unify p.x t.x
  if ← isDefEq p.s t.s then return ← finish t p r true
  let ls := [p.X.u,p.Y.u]
  let args := both p.X p.Y ++ #[t.n,p.f]
  if ← isDefEq p.s (univ p.X) then
    return mkAppN (mkConst ``SmoothAt.smoothWithin ls) (args ++ #[t.s,p.x, ← finish t p r true])
  fillOne <| mkAppN (mkConst ``SmoothWithin.mono_of_mem_nhdsWithin ls)
    (args ++ #[p.s,t.s,p.x, ← finish t p r true])

def compose (t p : View) (r : OpenRule) : MetaM Expr := do
  let g ← matchComp p.body t.body t.X.type p.X.type
  unifyType p.Y t.Y
  unify p.x (headNorm (mkApp g t.x))
  let full ← isDefEq p.s (univ p.X)
  let proof ← finish t p r false

  let ls := [t.X.u,p.X.u,p.Y.u]
  let args := both t.X p.X ++ #[t.n,g,t.s]
  let tail := #[t.x] ++ p.Y.args ++ #[p.f,proof]
  if full then
    fillOne <| mkAppN (mkConst ``SmoothAt.comp_smoothWithin ls) (args ++ tail)
  else
    fillOne (← fillOne <| mkAppN (mkConst ``SmoothWithin.comp' ls) (args ++ #[p.s] ++ tail))

def strategies (t : Pattern) (r : OpenRule) : List (MetaM Expr) :=
  match view? t, view? r.pat with
  | some t, some p =>
    if shapeOK 1 p.body t.body then [direct t p r, compose t p r]
    else []
  | _, _ => ({} : Engine.Config).strategies t r

end SmoothWithinRules

def config : Engine.Config := {
  strategies := SmoothWithinRules.strategies
  fast := SmoothWithinRules.fast
}

/-- Run the jet tactic on goals. -/
def solve (goals : List MVarId) : MetaM (List MVarId) :=
  Engine.solve config goals

open Lean.Elab.Tactic

/-- Smoothness automation. -/
elab &"jet" : tactic => liftMetaTactic (fun g => solve [g])

/-- `jet` with stronger defeq (can be expensive). -/
elab &"jet!" : tactic =>
  liftMetaTactic (fun g => Engine.solve {config with transparency := .default} [g])

/-- Run `jet` on all goals with shared cache. -/
elab &"jet_all" : tactic => do setGoals (← solve (← getGoals))

end
end

end Yamabe.Manifolds.Jet

end OAI
