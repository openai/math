module

public import OAI.NumberTheory.Langlands.Price.PostageDef
public import OAI.NumberTheory.Langlands.Price.SeqDefs

/-! API for specializing secondary bills using the primary price. -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.Price

open DG CategoryTheory

class PostageLaw : Prop where
  /-- Along any path piece with universal D-monotonicity. -/
  path {C : TriCat.{0}} {P : Price C} {W : C → ℂ} {k : ℝ} {X Y : C} :
    P.Complete → P.Capped W k →
    (∀ (Q : Price C) (p : ℝ), Q.D p X ≤ Q.D p Y) →
    ∀ p, ‖P.postage W p X - P.postage W p Y‖ ≤ P.allowance k p Y
  /-- Specialization along any comparison satisfying term-wise
  postage control. -/
  transfer {C E : DGCat.{0}} [Stable C] [Stable E]
      {P : Price C.triCat} {Q : Price E.triCat}
      {W : C.Obj → ℂ} {V : E.Obj → ℂ} {k : ℝ}
      {X U : Diag seq C} {Y T : Diag seq E} {f : X ⟶ U} {g : Y ⟶ T} :
    P.Complete → Q.Complete → P.Capped W k → Q.Capped V k →
    P.SRC f → Q.SRC g →
    (∀ p (n : ℕ), ‖P.postage W p (X.ob n) - Q.postage V p (Y.ob n)‖ ≤
      Q.allowance k p (Y.ob n)) →
    W (U.ob 0) = V (T.ob 0)

end OAI.NumberTheory.Langlands.Price
