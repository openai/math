module

public import OAI.NumberTheory.Langlands.Mover
public import OAI.CategoryTheory.Langlands.SwapRight
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Gathering commutes with swapping a spectator to the right
-/

public section

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands

open scoped Ac

private theorem exchange {C : Ac} [SemTensor C] (X Y Z V : C) :
    (tAssoc X Y Z).hom ▷ₐ V ≫ₐ (tSwapRight X (Y ⊗ₒ Z) V).hom =
      (tSwapRight (X ⊗ₒ Y) Z V).hom ≫ₐ
        (tSwapRight X Y V).hom ▷ₐ Z ≫ₐ (tAssoc (X ⊗ₒ V) Y Z).hom := by
  apply (tSwapRight X V (Y ⊗ₒ Z)).hom_isIso.cancel_right.mp
  simp only [Mor.seq_assoc, tSwapRight_invol, Mor.seq_aid]
  rw [← tSwapRight_mul, ← raₐ% wr_seq, tSwapRight_invol, tMap_aid, Mor.aid_seq,
    raₐ% tSwapRight_invol]

namespace TFun

variable {R : _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith} {W : Ac} [Tensor W] (F : TFun W R.B)

theorem gather_swap (X V : R.C) (P Q : W) :
    (F.gather X P Q).hom ▷ₐ V ≫ₐ (tSwapRight ..).hom =
      (tSwapRight (X ⊗ₒ R.obj (F P)) (R.obj (F Q)) V).hom ≫ₐ
        (tSwapRight X (R.obj (F P)) V).hom ▷ₐ _ ≫ₐ (F.gather (X ⊗ₒ V) P Q).hom := by
  simp only [gather, IsoA.trans, IsoA.tensor, IsoA.refl]
  rw [wr_seq, Mor.seq_assoc, tSwapRight_nat, tMap_aid, raₐ% exchange]

theorem dropWire_swap (X V : R.C) :
    (F.dropWire X).hom ▷ₐ V =
      (tSwapRight X (R.obj (F (tUnit W))) V).hom ≫ₐ (F.dropWire (X ⊗ₒ V)).hom := by
  simp only [dropWire, IsoA.trans, IsoA.tensor, IsoA.refl]
  have h := tSwapRight_nat (aid X) (R.obj.iso F.unit.symm).hom (aid V)
  rw [tMap_aid] at h
  rw [wr_seq, ← raₐ% h, ← tSwapRight_unit X V]
  exact congrArg (_ ≫ₐ ·) ((raₐ% tSwapRight_invol) X (tUnit R.C) V
    ((tRUnit X).hom ▷ₐ V)).symm

end TFun
end OAI.NumberTheory.Langlands
