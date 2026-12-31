module

public import OAI.NumberTheory.Langlands.LocalExactTensor
public import OAI.NumberTheory.Langlands.AF.LocalExact.LocalExactCForm
public import OAI.NumberTheory.Langlands.CTensor

/-! # Length preserving tensor local passage -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.STFun.LocalTensor

open CategoryTheory.Langlands
open scoped Ac

universe u
variable [GenericKit.{u}]
variable {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C]
variable {D : Ac.{u}} [Abel D] [TauDepth D] [Measured D] [LengthComplete D]
  [LocalCore D] [SemTensor D] [TailTensor D]
variable {F : STFun C D} (h : F.LocalTensor) (k : F.Scales 1)
variable {P Q : FG C}

@[instance_reducible] def fgT : TFun (FG C) (FG D) :=
  { (FG.loc C).descT (FG.monoidal C) (h.fbT.seq (genT D)) (h.fg_inverts k)
    with toAF := h.fg k }

def mul (P Q : FG C) :
    IsoA (h.fg k P ⊗ₒ h.fg k Q) (h.fg k (P ⊗ₒ Q)) :=
  (h.fgT k).mul P Q

theorem mul_gen (A B : FB C) :
    h.mul k (gen C A) (gen C B) = (gen D).iso (h.fbT.mul A B) :=
  IsoA.ext (Mor.aid_seq ((gen D).map (h.fbT.mul A B).hom))

open LForm

omit [LocalCore C] [SemTensor C] [TailTensor C] in
private theorem chart_square {A B : FB C} {L : LForm P} {M : LForm Q}
    (a : L.Chart A) (b : M.Chart B) (u : IsoA A B) (e : IsoA P Q)
    (r : a.iso.hom ≫ₐ e.hom = (gen C).map u.hom ≫ₐ b.iso.hom) :
    M = L.reframe e := by
  symm
  rw [reframe_eq_iff, a.integral_iff b,b.integral_iff a]
  refine ⟨⟨_,r.symm⟩,u.inv,?_⟩
  apply e.hom_monic.cancel.mp
  rw [Mor.seq_assoc,r, ← Mor.seq_assoc, ← AF.map_seq]
  simp

theorem form_tensor (L : LForm P) (M : LForm Q) :
    h.form k (L.tensor M) =
      ((h.form k L).tensor (h.form k M)).reframe (h.mul k P Q) := by
  refine chart_square ((h.chart k L.chart).tensor (h.chart k M.chart))
    (h.chart k (L.chart.tensor M.chart)) (h.fbT.mul _ _) _ ?_
  have r : _ = (h.mul k _ _).hom ≫ₐ _ :=
    (h.fgT k).mul_nat L.chart.iso.hom M.chart.iso.hom
  rw [mul_gen] at r
  exact r

open Geometry.Langlands.Finish

theorem cform_tensor (x : CForm P) (y : CForm Q) :
    h.cform k (CForm.tensor x y) =
      CForm.reframe (h.mul k P Q) (CForm.tensor (h.cform k x) (h.cform k y)) := by
  refine ind₂ x y (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro _ _
  simp [h.form_tensor k]

end OAI.NumberTheory.Langlands.STFun.LocalTensor
