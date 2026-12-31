module

public import OAI.NumberTheory.Langlands.PortArray
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-! # Repetition ports: product laws -/

public section
namespace OAI.NumberTheory.Langlands.Port

open scoped Ac
open copies

variable {A : Ac} [Tensor A] (I J : Type*) [Finite I] [Finite J]

private theorem tensor_repeat_base (X Y Z : A) :
    (inr X Y).tensor (refl Z) =
      (inr X (Y ⊗ₒ Z)).trans (ofIso (tAssoc ..).symm) := by
  conv_lhs => arg 2; unfold refl ofIso
  unfold inr
  rw [tensor_mk, trans_mk_ofIso]
  exact mk_eq_mk.mpr ⟨tRUnit _, by unfold tInterchange; strings⟩

theorem rep_tensor (X Y : A) :
    ((rep I X).tensor (refl Y)).trans (ofIso ((tRight Y).biproIso _)) =
      rep I (X ⊗ₒ Y) := by
  unfold rep
  conv_lhs => rw [← trans_refl (refl Y)]
  rw [← tensor_trans_tensor, tensor_repeat_base, trans_assoc, trans_assoc, refl, ← ofIso_tensor,
    ← ofIso_trans, ← ofIso_trans]
  apply congrArg ((inr ..).trans)
  apply congrArg ofIso
  apply IsoA.ext
  simp [IsoA.tensor, ← unfoldReg_assoc]

private theorem rep_chain (X Y Z : A) :
    (inr Y Z).trans (inr X (Y ⊗ₒ Z)) =
      (inr (X ⊗ₒ Y) Z).trans (ofIso (tAssoc ..)) := by
  unfold inr
  rw [trans_mk, trans_mk_ofIso]
  exact mk_eq_mk.mpr ⟨tBraid .., by strings⟩

private noncomputable def two (A : Ac) [Tensor A] :
    IsoA (Reg A I ⊗ₒ Reg A J) (Reg A (I × J)) :=
  (unfoldReg I _).trans (bipro.flattenProd (fun _ : I × J => tUnit A))

private theorem two_square (X : A) :
    (tAssoc (Reg A I) (Reg A J) X).hom ≫ₐ
      _ ◁ₐ (unfoldReg J X).hom ≫ₐ
      (unfoldReg I _).hom ≫ₐ (bipro.flattenProd (fun _ : I × J => X)).hom =
    (two I J A).hom ▷ₐ X ≫ₐ (unfoldReg (I × J) X).hom := by
  apply bipro.ext_in
  rintro ⟨i,j⟩
  simp only [Mor.seq_assoc, unfoldReg_proj]
  rw [← Mor.seq_assoc _ (_ ▷ₐ X), ← wr_seq]
  simp [two]

  rw [← Mor.seq_assoc _ (unfoldReg _ _).hom, unfoldReg_nat]
  simp

  rw [← Mor.seq_assoc (unfoldReg _ _).hom, unfoldReg_proj, unfoldReg_proj,
    ← Mor.seq_assoc (unfoldReg _ _).hom, unfoldReg_proj]
  strings

theorem rep_chain_prod (X : A) :
    (rep J X).trans ((rep I _).trans
      (ofIso (bipro.flattenProd (fun _ : I × J => X)))) = rep (I × J) X := by
  have mid :
      (ofIso (unfoldReg J X)).trans (inr (Reg A I) (copies J X)) =
      (inr ..).trans (ofIso ((IsoA.refl _).tensor (unfoldReg J X))) := by
    rw [ofIso_tensor, inr_trans_tensor]
  have last :
      inr (Reg A (I × J)) X =
      (inr ..).trans (ofIso ((two I J A).tensor (.refl X))) := by
    rw [ofIso_tensor, inr_trans_tensor, ofIso_refl, refl_trans]
  unfold rep
  simp only [trans_assoc]
  rw [← trans_assoc (ofIso _), mid, trans_assoc, ← trans_assoc, rep_chain, last]
  simp only [trans_assoc, ← ofIso_trans]
  apply congrArg ((inr ..).trans)
  apply congrArg ofIso
  exact IsoA.ext (two_square I J X)

end OAI.NumberTheory.Langlands.Port
