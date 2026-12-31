module

public import OAI.CategoryTheory.Langlands.SwapRight
public import OAI.NumberTheory.Langlands.TensorFunctorComposition
import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.NumberTheory.Langlands.AcReassociation

/-! Compatibility with swap -/

public section

namespace OAI.NumberTheory.Langlands.STFun

open CategoryTheory.Langlands

open scoped Ac

variable {C D : Ac} [SemTensor C] [SemTensor D] (F : STFun C D)

theorem mul_tSwapRight (X Y Z : C) :
    (F.mul X Y).hom ▷ₐ F Z ≫ₐ (F.mul _ _).hom ≫ₐ F.map (tSwapRight X Y Z).hom =
      (tSwapRight (F X) (F Y) (F Z)).hom ≫ₐ (F.mul X Z).hom ▷ₐ F Y ≫ₐ (F.mul _ _).hom := by
  have hi : (F.map (tAssoc X Z Y).hom).IsIso := (F.iso (tAssoc X Z Y)).hom_isIso
  apply hi.cancel_right.mp
  simp only [Mor.seq_assoc]
  rw [← F.map_seq, tSwapRight_assoc, F.map_seq, raₐ% F.assoc, F.assoc,
    raₐ% tSwapRight_assoc, ← F.mul_nat_left, ← raₐ% wl_seq, F.braid, raₐ% wl_seq]

theorem mul_inv_tSwapRight (X Y Z : C) :
    (F.mul (X ⊗ₒ Y) Z).inv ≫ₐ (F.mul X Y).inv ▷ₐ F Z ≫ₐ
      (tSwapRight (F X) (F Y) (F Z)).hom =
      F.map (tSwapRight X Y Z).hom ≫ₐ (F.mul _ _).inv ≫ₐ (F.mul X Z).inv ▷ₐ F Y := by
  let e (X Y Z : C) :=
    ((F.mul X Y).tensor (.refl (F Z))).trans (F.mul _ _)
  rw [← Mor.seq_assoc]
  symm
  apply IsoA.inv_natural (e := e X Y Z) (e' := e X Z Y)
  exact ((Mor.seq_assoc ..).trans (F.mul_tSwapRight ..)).symm

end OAI.NumberTheory.Langlands.STFun

