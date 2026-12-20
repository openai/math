module

public import OAI.NumberTheory.ShaFiniteness.Bundle.WC.Spec

/-! Defect formulas. -/

@[expose] public section
noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.ShaFiniteness.WC.Bundle
open Stage Stage.Obj Tower

variable {V : Type} {wt : V → ℝ} {W : WC wt} [W.Sound]
variable (A B : W.Bundle)


variable {A B} {f : A.obj ⟶ₒ B.obj} {k : ℝ}
variable {v} {g : A.loc v ⟶ₜ B.loc v}

theorem Fee.test (hf : A.Fee B f k) (h : A.Spec B f v g) (X Y d) :
    A.deg X + B.deg Y + ↑(wt v * h.defect X Y d) ≤
      A.deg (X ⊓ f.comap Y) + B.deg (f.map X ⊔ Y) + ↑k := by
  classical
  simpa using hf.rebate X Y {v} (fun _ => h.defect X Y d)
    (by simpa using (show ∃ g d', ∃ q : A.Spec B f v g, h.defect X Y d ≤ q.defect X Y d'
      from ⟨_,_,h,le_rfl⟩))

namespace Spec
variable (h : A.Spec B f v g) (X : A.obj.Cut) (Y : B.obj.Cut)

theorem pass_le (d) :
    (h.bar d).map (A.trace v d X) ⊔ B.trace v d Y ≤ B.trace v d (f.map X ⊔ Y) :=
  sup_le (h.bar_map_le _ le_sup_left) (B.trace_mono _ _ le_sup_right)

theorem le_stop (d) :
    A.trace v d (X ⊓ f.comap Y) ≤
      A.trace v d X ⊓ (h.bar d).comap (B.trace v d Y) :=
  le_inf (A.trace_mono _ _ inf_le_left)
    (((h.bar d).gc _ _).mp (h.bar_map_le _ ((f.gc _ _).mpr inf_le_right)))


theorem defect_nonneg (d) : 0 ≤ h.defect X Y d :=
  sub_nonneg.mpr (len_mono (h.pass_le X Y d))

theorem defect_eq_gap {d} (hd : 0 ≤ d) :
    h.defect X Y d = gap (f.map X) Y * d -
      gap ((h.bar d).map (A.trace v d X)) (B.trace v d Y) := by
  rw [defect,gap_eq_sup,gap_eq_sup,B.len_trace v hd,B.len_trace v hd]
  ring

theorem defect_eq_stop {d} (hd : 0 ≤ d) :
    h.defect X Y d =
      len (A.trace v d X ⊓ (h.bar d).comap (B.trace v d Y)) -
      len (A.trace v d (X ⊓ f.comap Y)) := by
  rw [defect_eq_gap h X Y hd, Obj.Hom.gap_map,Obj.Hom.gap_map,
    gap_eq,gap_eq,A.len_trace v hd,A.len_trace v hd]
  ring

theorem exact_of_zero {d} (hd : 0 ≤ d) (h0 : h.defect X Y d = 0) :
    A.trace v d (X ⊓ f.comap Y) =
      A.trace v d X ⊓ (h.bar d).comap (B.trace v d Y) ∧
    B.trace v d (f.map X ⊔ Y) =
      (h.bar d).map (A.trace v d X) ⊔ B.trace v d Y := by
  constructor
  · rw [h.defect_eq_stop _ _ hd,sub_eq_zero] at h0
    exact eq_of_len_eq (h.le_stop X Y d) h0.symm
  · rw [defect,sub_eq_zero] at h0
    exact (eq_of_len_eq (h.pass_le X Y d) h0.symm).symm

end OAI.NumberTheory.ShaFiniteness.WC.Bundle.Spec
