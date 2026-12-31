module

public import OAI.NumberTheory.Langlands.TensorSq
public import OAI.NumberTheory.Langlands.TensorIsomorphisms

/-!
# Lift interval cuts through replica cylinders
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Threshold

open CategoryTheory.Langlands

open scoped Ac
open Sq

variable {C : Ac} [Abel C] [Tensor C] [TensorExact C]
  {X Y Z W A B : C} (q : Sq X Y)

private theorem square_assoc_inv (r : Sq Z W) (s : Sq A B) :
    (q.tensor (r.tensor s)).Square ((q.tensor r).tensor s)
      (tAssoc X Z A).inv (tAssoc Y W B).inv := by
  induction q using span_induction
  induction r using span_induction
  induction s using span_induction
  rw [tensor_span, tensor_span, tensor_span, tensor_span]
  exact square_span _ (tAssoc_inv_nat ..) (tAssoc_inv_nat ..)

lemma pull_cyl (Z : C) (x : Sb Y) :
    (q.tensor (.refl Z)).pull ((tRight Z).sub x) = (tRight Z).sub (q.pull x) := by
  rw [← Sb.tensor_top, tensor_pull_cyl]
  simp [Sb.tensor_top]

lemma pull_cyl12 (x : Sb (Y ⊗ₒ Z)) :
    (q.tensor (.refl _)).pull ((tAssoc ..).hom.push ((tRight W).sub x)) =
      (tAssoc ..).hom.push ((tRight W).sub ((q.tensor (.refl Z)).pull x)) := by
  rw [← tensor_refl_refl, ← (q.square_assoc (.refl Z) (.refl W)).push_pull_iso
    (square_assoc_inv _ _ _), pull_cyl]

lemma pull_whisker (e : IsoA Z W) (x : Sb (Y ⊗ₒ Z)) :
    (q.tensor (.refl W)).pull ((Y ◁ₐ e.hom).push x) =
      (X ◁ₐ e.hom).push ((q.tensor (.refl Z)).pull x) :=
  (Square.push_pull_iso (e := (IsoA.refl X).tensor e) (e' := (IsoA.refl Y).tensor e)
    (q.square_aid.tensor (square_refl e.hom)) (q.square_aid.tensor (square_refl e.inv)) x).symm

end OAI.NumberTheory.Langlands.FundamentalCurve.Threshold
