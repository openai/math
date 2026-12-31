module

public import OAI.NumberTheory.Langlands.StringNet.Restring.Cut
public import OAI.NumberTheory.Langlands.StringNet.Restring.Route

/-!
# Local string-diagram rewriting

Rewrite the left side of a goal (morphism equality)
once by a user lemma. Make a morphism expression with a hole, around a subdiagram
matching the lemma lhs at a specified occurrence. Certify coherence between the old
lhs and the expression with lemma lhs plugged in (using the `strings` proof engine).
-/

namespace OAI.NumberTheory.Langlands.StringNet.Restring

universe u

public theorem splice (α β : Type u) (x y : β) (f : α → β) (p q : α)
    (h : p = q) (k : x = f p) (t : f q = y) : x = y :=
  k.trans ((congrArg f h).trans t)

meta section

open Lean Meta Elab Tactic Reify

private def mor (c : Cat) (e : Equation) :=
  mkApp2 (c.arrowHead ``Mor) e.src e.tgt

private def eqn (c : Cat) (e : Equation) :=
  mkApp3 (mkConst ``Eq [c.u.succ]) (mor c e) e.lhs e.rhs

/-- Return proof waiting for the new goal, and new goal. -/
private def step (transparency : TransparencyMode) (c : Cat) (e r : Equation)
    (a : Anchors) (h : Expr) : MetaM (Expr × Expr) := do
  let (d, w) ← diagrams transparency c e r
  let α := mor c r
  let body ← withLocalDeclD `hole α fun z => do
    let order ← schedule a d w z
    return (← route d order).abstract #[z]
  let f := mkLambda `hole .default α body
  let before := body.instantiate1 r.lhs
  let after := body.instantiate1 r.rhs
  trace[OAI.NumberTheory.Langlands.StringNet.Restring] "window context:{indentExpr f}"
  let k ← prove (← reify ⟨#[], transparency⟩ c e.src e.tgt e.lhs before)
  withTransparency .all do
    ensureSame (← inferType k) (eqn c { e with rhs := before })
  let proof := mkAppN (mkConst ``splice [c.u]) #[α, mor c e, e.lhs, e.rhs, f, r.lhs, r.rhs, h, k]
  return (proof, eqn c { e with lhs := after })

private def parse (ty : Expr) : MetaM (Expr × Equation) := do
  let ty ← instantiateMVars (← whnfD ty)
  if ty.hasExprMVar then throwError "unresolved metavariables in equality"
  match_expr ty with
  | Eq m lhs rhs =>
    match_expr head m with
    | Mor c x y => return (c, ⟨x, y, lhs, rhs⟩)
    | _ => throwError "expected Mor, got{indentExpr m}"
  | _ => throwError "expected equality, got{indentExpr ty}"

private def category (c : Expr) : MetaM Cat := do
  let ty ← instantiateMVars (← whnfD (← inferType c))
  let .const _ [u] := ty.consumeMData | throwError "expected Ac, got{indentExpr ty}"
  let inst ← synthInstance (mkApp (mkConst ``Tensor [u]) c)
  return ⟨u, c, ← instantiateMVars inst⟩

private def tactic (transparency : TransparencyMode) (a : Anchors) (h : Term) :
    TacticM Unit := withMainContext do
  let g ← getMainGoal
  let h ← elabTermEnsuringType h none
  if h.hasExprMVar then throwError "unresolved metavariables in rule"
  let (c, e) ← parse (← g.getType)
  let (c', r) ← parse (← inferType h)
  let c ← category c
  if c.inst.hasExprMVar then throwError "unresolved metavariables in tensor instance"
  -- Pin inputs: don't use matching to instantiate anything.
  let (proof, target) ← liftMetaM <| withNewMCtxDepth do
    ensureSame c.val c'
    let result ← step transparency c e r a h
    unless (← getPostponed).isEmpty do throwError "unresolved universe constraints"
    return result
  unless (← g.isAssignable) && !(← g.isAssignedOrDelayedAssigned) do
    throwError "goal already assigned or unavailable"
  let t ← mkFreshExprSyntheticOpaqueMVar target (← g.getTag)
  unless ← g.checkedAssign (mkApp proof t) do throwError "cannot assign goal"
  replaceMainGoal [t.mvarId!]

end
end OAI.NumberTheory.Langlands.StringNet.Restring

public meta section

namespace OAI.NumberTheory.Langlands.Ac

open Lean Elab Tactic

syntax restringGate := num " => " num
syntax restringSpec :=
  (atomic(" (" &"gates" " := ") "[" restringGate,* "]" ")")?
  (atomic(" (" &"through" " := ") "[" num,* "]" ")")?
  ppSpace term

/-- Rewrite the lhs string diagram once by a given equality.
Optional arguments before the lemma: `(gates := [1 => 2])` etc. to anchor ambiguous
gates; `(through := [0, 3])` etc. (required for wires passing through rule lhs). -/
scoped syntax &"restring" restringSpec : tactic

/-- Like `restring`, with default transparency for atom matching (as in `strings!`). -/
scoped syntax &"restring!" restringSpec : tactic

private def restringTac (mode : Meta.TransparencyMode) (spec : TSyntax ``restringSpec) :
    TacticM Unit := do
  let `(restringSpec| $[(gates := [$gs,*])]? $[(through := [$ts,*])]? $h) := spec
    | throwUnsupportedSyntax
  let gs ← (gs.map (·.getElems) |>.getD #[]).mapM fun
    | `(restringGate| $i => $j) => pure (i.getNat, j.getNat)
    | _ => throwUnsupportedSyntax
  let ts := (ts.map (·.getElems) |>.getD #[]).map (·.getNat)
  StringNet.Restring.tactic mode ⟨gs, ts⟩ h

elab_rules : tactic
  | `(tactic| restring $spec:restringSpec) => restringTac .instances spec
  | `(tactic| restring! $spec:restringSpec) => restringTac .default spec

end OAI.NumberTheory.Langlands.Ac
end

/-! ## Examples -/

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} [Tensor C] {X Y Z : C}

example (f : Mor X Y) (g : Mor Y Z) (k : Mor X Z) (h : f ≫ₐ g = k) (w : Mor Z X) :
    f ⊗ₐ w ≫ₐ (tBraid _ _).hom ≫ₐ X ◁ₐ g =
      (tBraid _ _).hom ≫ₐ w ⊗ₐ k := by
  restring h
  strings

example (f : Mor X X) (p : Mor (X ⊗ₒ X) (X ⊗ₒ X)) (h : p = f ▷ₐ X) :
    (f ⊗ₐ f) ▷ₐ X =
      (f ▷ₐ X) ▷ₐ X ≫ₐ (tAssoc ..).hom ≫ₐ X ◁ₐ p ≫ₐ (tAssoc ..).inv := by
  restring (gates := [1 => 2]) (through := [2]) h.symm
  strings

end OAI.NumberTheory.Langlands
