module

public import OAI.NumberTheory.Langlands.StringNet.Reify.Parse
public import OAI.NumberTheory.Langlands.StringNet.StringBuild

/-!
# Tactic for symmetric monoidal string diagrams
-/

public meta section

namespace OAI.NumberTheory.Langlands

open Lean Meta Elab Tactic

namespace StringNet.Reify

private def universeOf (c : Expr) : MetaM Level := do
  let ty ← whnfD (← inferType c)
  let .const _ [u] := ty.consumeMData | throwError "expected Ac, got {ty}"
  return u

private def categoryOf (c : Expr) : MetaM Cat := do
  let u ← universeOf c
  let inst ← synthInstance (mkApp (mkConst ``Tensor [u]) c)
  return ⟨u, c, ← instantiateMVars inst⟩

private def functor (f : Expr) : MetaM Fn := do
  let f ← instantiateMVars f
  let ty ← whnfD (← instantiateMVars (← inferType f))
  match_expr ty with
  | TFun c d i j => return ⟨⟨← universeOf c, c, i⟩, ⟨← universeOf d, d, j⟩, f⟩
  | _ => throwError "expected a TFun, got type{indentExpr ty}"

private def arrowProof (cfg : Config) (c : Cat) (x y f g : Expr) : MetaM Expr :=
  withNewMCtxDepth do
    let proof ← prove (← reify cfg c x y f g)
    let ty ← inferType proof
    -- Compare with expected Mor-typed equality (not just the inferred type of f).
    let expected := mkApp3 (mkConst ``Eq [c.u.succ])
      (mkApp2 (c.arrowHead ``Mor) x y) f g
    unless ← withTransparency .all (isDefEq ty expected) do
      throwError "failed to align generated equality{indentExpr ty}"
    unless (← getPostponed).isEmpty do throwError "unresolved universe constraints"
    return proof

private def equalityProof (cfg : Config) (ty f g : Expr) : MetaM Expr := do
  match_expr head ty with
  | Mor c x y => arrowProof cfg (← categoryOf c) x y f g
  | IsoA c x y =>
    let c ← categoryOf c
    let proof ← arrowProof cfg c x y (c.proj x y f false) (c.proj x y g false)
    return mkAppN (c.arrowHead ``IsoA.ext) #[x, y, f, g, proof]
  | _ => throwError "expected Mor or IsoA, got{indentExpr ty}"

def tactic (transparency : TransparencyMode) (fs : Array Term) : TacticM Unit :=
  closeMainGoalUsing `strings fun tgt _ => do
    let fs ← fs.mapM fun f => elabTermEnsuringType f none
    let cfg : Config := ⟨← fs.mapM fun f => (do functor f), transparency⟩
    let tgt ← whnfD (← instantiateMVars tgt)
    match_expr tgt with
    | Eq ty f g => equalityProof cfg ty f g
    | _ => throwError "expected equality target"

end StringNet.Reify

namespace Ac

/-- Prove morphism or isomorphism equality by matching string diagrams.
Optionally list `TFun`s in brackets; their actions and structural maps are recognized.
-/
scoped syntax &"strings" (" [" term,* "]")? : tactic

/-- Like `strings`, using default transparency (rather than instances) for atom matching. -/
scoped syntax &"strings!" (" [" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| strings $[[$fs,*]]?) =>
    StringNet.Reify.tactic .instances (fs.map (·.getElems) |>.getD #[])
  | `(tactic| strings! $[[$fs,*]]?) =>
    StringNet.Reify.tactic .default (fs.map (·.getElems) |>.getD #[])

end Ac

end OAI.NumberTheory.Langlands

end

/-! ## Examples -/

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C D E : Ac} [Tensor C] [Tensor D] [Tensor E]
variable (F : TFun C D) (G : TFun D E)

example (X : C) : aid X = aid X := by strings

example (X : C) : (tLUnit X).hom =
    (tBraid X _).inv ≫ₐ (tRUnit X).hom := by
  strings

example {X Y Z : C} (f : Mor X Y) (g : Mor Y Z) :
    (f ≫ₐ g) ⊗ₐ g =
      X ◁ₐ g ≫ₐ (tBraid _ _).hom ≫ₐ Z ◁ₐ f ≫ₐ
        (tBraid _ _).hom ≫ₐ g ▷ₐ Z := by
  strings

example (a b : Mor (tUnit C) (tUnit C)) : a ≫ₐ b = b ≫ₐ a := by strings!

example (X Y Z : C) :
    (tAssoc X Y Z).trans (tBraid _ _) =
      (tAssoc X Y Z).trans (tBraid _ _).symm := by
  strings

example (X Y Z : C) (f : Mor X (Y ⊗ₒ Z)) :
    G.map (F.map (f ≫ₐ (tBraid _ _).hom)) ≫ₐ
        G.map (F.mul _ _).inv ≫ₐ (G.mul _ _).inv =
      G.map (F.map f ≫ₐ (F.mul _ _).inv) ≫ₐ
        (G.mul _ _).inv ≫ₐ (tBraid _ _).hom := by
  strings [F, G]

end OAI.NumberTheory.Langlands
