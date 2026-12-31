module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.ReleaseCross
import OAI.CategoryTheory.Langlands.TensorUnitCoherence

/-!
# Associativity of folding
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify

open CategoryTheory.Langlands

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith}
variable {U V X : R.C} (f : Mor (U ⊗ₒ X) (V ⊗ₒ X))

theorem fold_shift (A : R.C) :
    foldMap A f ≫ₐ (tAssoc A V X).hom =
      (tAssoc A U X).hom ≫ₐ A ◁ₐ f := by
  simp [foldMap]

theorem fold_assoc (A B : R.C) :
    foldMap (A ⊗ₒ B) f ≫ₐ (tAssoc A B V).hom ▷ₐ X =
      (tAssoc A B U).hom ▷ₐ X ≫ₐ foldMap A (foldMap B f) := by
  apply (tAssoc A (B ⊗ₒ V) X).hom_monic.cancel.mp
  rw [Mor.seq_assoc, Mor.seq_assoc, fold_shift]
  apply ((tLeft A).iso (tAssoc B V X)).hom_monic.cancel.mp
  change _ ≫ₐ A ◁ₐ (tAssoc B V X).hom = _ ≫ₐ A ◁ₐ (tAssoc B V X).hom
  simp only [Mor.seq_assoc]
  rw [tPentagon, ← Mor.seq_assoc, fold_shift, Mor.seq_assoc, tAssoc_nat₃,
    ← Mor.seq_assoc, ← tPentagon]
  simp only [Mor.seq_assoc]
  rw [← tMap_seq (aid A) (aid A) _ (tAssoc B V X).hom, fold_shift, tMap_seq]

theorem fold_natural {A B} (g : Mor A B) :
    foldMap A f ≫ₐ (g ▷ₐ V) ▷ₐ X = (g ▷ₐ U) ▷ₐ X ≫ₐ foldMap B f := by
  apply (tAssoc B V X).hom_monic.cancel.mp
  rw [Mor.seq_assoc, Mor.seq_assoc, fold_shift, tAssoc_nat₁,
    ← Mor.seq_assoc, fold_shift, ← Mor.seq_assoc _ _ (B ◁ₐ f), tAssoc_nat₁]
  simp only [Mor.seq_assoc]
  rw [← tMap_seq (aid A), ← tMap_seq g, Mor.aid_seq, Mor.seq_aid, Mor.aid_seq, Mor.seq_aid]

variable {E D : R.Bundle} (p : Pad E D)

theorem fold_extend (U V : R.Bundle) (f : Mor (U.obj ⊗ₒ X) (V.obj ⊗ₒ X)) :
    foldMap D.obj f ≫ₐ (p.extend V).e.inv ▷ₐ X =
      (p.extend U).e.inv ▷ₐ X ≫ₐ foldMap p.carrier.obj (foldMap E.obj f) := by
  change foldMap D.obj f ≫ₐ ((tRight X).map (_ ≫ₐ _)) =
    ((tRight X).map (_ ≫ₐ _)) ≫ₐ _
  erw [AF.map_seq, AF.map_seq, ← Mor.seq_assoc]
  change (foldMap D.obj f ≫ₐ (p.e.inv ▷ₐ V.obj) ▷ₐ X) ≫ₐ
    (tAssoc p.carrier.obj E.obj V.obj).hom ▷ₐ X = _
  rw [fold_natural, Mor.seq_assoc, fold_assoc, ← Mor.seq_assoc]
  rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify
