module

public import OAI.NumberTheory.Langlands.Port.TensorLaws
public import OAI.NumberTheory.Langlands.Port.Laws
public import OAI.NumberTheory.Langlands.CopyArrays
public import OAI.NumberTheory.Langlands.AbelBipro

import OAI.NumberTheory.Langlands.StringDiagramTactic

/-! # Array port -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} [Tensor C] (I : Type*) [Finite I] {X Y Z : C}

namespace copies

abbrev Reg (C : Ac) [Tensor C] (I : Type*) [Finite I] := copies I (tUnit C)

def unfoldReg (X : C) : IsoA (Reg C I ⊗ₒ X) (copies I X) :=
  ((tRight X).biproIso _).trans (bipro.iso (fun _ => tLUnit X))

theorem unfoldReg_proj (X : C) (i : I) :
    (unfoldReg I X).hom ≫ₐ bipro.proj _ i =
      bipro.proj _ i ▷ₐ X ≫ₐ (tLUnit X).hom := by
  simp [unfoldReg]
  rfl

theorem unfoldReg_nat (f : Mor X Y) :
    _ ◁ₐ f ≫ₐ (unfoldReg I Y).hom =
      (unfoldReg I X).hom ≫ₐ bipro.map (fun _ => f) := by
  refine bipro.ext_in fun i => ?_
  simp [unfoldReg_proj]
  rw [← Mor.seq_assoc _ (bipro.proj _ i), unfoldReg_proj]
  strings

theorem unfoldReg_assoc (X Y : C) :
    (tAssoc ..).hom ≫ₐ (unfoldReg I (X ⊗ₒ Y)).hom =
      (unfoldReg I X).hom ▷ₐ Y ≫ₐ ((tRight Y).biproIso _).hom := by
  refine bipro.ext_in fun i => ?_
  simp [unfoldReg_proj, tRight]

  rw [← wr_seq, unfoldReg_proj]
  strings

end copies

namespace Port
open copies

/-- Port from an object into a free array. -/
def rep (X : C) : Port X (copies I X) :=
  (inr ..).trans (ofIso (unfoldReg I X))

@[simp] theorem insert_rep (f : Mor X X) :
    (rep I X).insert f = bipro.map (fun _ => f) := by
  rw [rep, insert_trans, insert_inr, insert_ofIso, unfoldReg_nat]
  simp

/-- Array of a port (synchronously). -/
def array (p : Port X Y) : Port (copies I X) (copies I Y) :=
  (ofIso (unfoldReg I X).symm).trans <|
    ((refl _).tensor p).trans (ofIso (unfoldReg I Y))

theorem cancel_iso (e : IsoA X Y) (p : Port X Z) :
    (ofIso e).trans ((ofIso e.symm).trans p) = p := by
  rw [← trans_assoc, ← ofIso_trans]
  simp

theorem array_reg (p : Port X Y) :
    (ofIso (unfoldReg I X)).trans (p.array I) =
      ((refl _).tensor p).trans (ofIso (unfoldReg I Y)) :=
  cancel_iso ..

theorem rep_array (p : Port X Y) :
    (rep I X).trans (p.array I) = p.trans (rep I Y) := by
  rw [rep, trans_assoc, array_reg, ← trans_assoc, inr_trans_tensor, trans_assoc]
  rfl

theorem array_trans (p : Port X Y) (q : Port Y Z) :
    (p.trans q).array I = (p.array I).trans (q.array I) := by
  simp only [array, trans_assoc, cancel_iso]
  rw [← trans_assoc ((refl _).tensor p), tensor_trans_tensor, refl_trans]

@[simp] theorem array_refl (X : C) : (refl X).array I = refl _ := by
  rw [array, refl_tensor, refl_trans, ← ofIso_trans]; simp

theorem array_iso (e : IsoA X Y) :
    (ofIso e).array I = ofIso (bipro.iso (fun _ => e)) := by
  rw [array, refl, ← ofIso_tensor, ← ofIso_trans, ← ofIso_trans]
  exact congrArg ofIso (IsoA.ext (by simp [IsoA.tensor, unfoldReg_nat]))

theorem tensor_inl (X Y Z : C) :
    (refl X).tensor (inl Y Z) = (inl ..).trans (ofIso (tAssoc ..)) := by
  unfold refl ofIso inl
  rw [tensor_mk, trans_mk]
  refine mk_eq_mk.mpr ⟨(tBraid _ _), ?_⟩
  unfold tInterchange; strings

theorem array_inl (X Y : C) :
    (inl X Y).array I = mk Y ((tRight Y).biproIso _) := by
  rw [array, tensor_inl, inl, trans_mk_ofIso, trans_mk_ofIso, trans_ofIso_mk]
  apply congrArg (mk _)
  apply IsoA.ext
  simp only [IsoA.trans_hom, IsoA.refl_hom, IsoA.tensor, IsoA.symm_hom, Mor.aid_seq, unfoldReg_assoc]
  rw [← Mor.seq_assoc, ← wr_seq]
  simp

theorem array_mk (P : C) (e : IsoA (X ⊗ₒ P) Y) :
    (mk P e).array I = mk P (((tRight P).biproIso _).trans (bipro.iso (fun _ => e))) := by
  rw [← inl_ofIso, array_trans, array_inl, array_iso, trans_mk_ofIso]

end Port
end OAI.NumberTheory.Langlands

