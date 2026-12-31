module

public import OAI.NumberTheory.Langlands.Oscillation

/-!
# Inversion pair criterion
-/

@[expose] public section
noncomputable section

open Complex MeasureTheory Set Filter
open scoped Real ComplexConjugate Topology

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

open Analysis.Langlands


variable {f : ℝ → ℂ}
lemma inverts_angFT (hf : Integrable f) (hc : Continuous f)
    (hl : Integrable (fun t ↦ ‖angFT f t‖ * Real.log (2+|t|))) :
    Inverts f (angFT f) := by
  have hi : Integrable (angFT f) := by
    refine (hl.div_const (Real.log 2)).mono' (continuous_angFT f).aestronglyMeasurable ?_
    refine ae_of_all _ fun t ↦ ?_
    rw [le_div_iff₀ (Real.log_pos (by norm_num) : 0 < Real.log 2)]
    gcongr
    exact le_add_of_nonneg_right (abs_nonneg _)
  refine ⟨continuous_angFT f, hl, fun x ↦ ?_⟩
  have ih : HasIntegralValue volume
      (fun t : ℝ ↦ exp (I * ↑(-x) * t) • angFT f t) (angFT (angFT f) (-x)) :=
    ⟨(laplaceIntegrable_I_mul (-x)).mpr hi, rfl⟩
  refine ih.congr (fun t ↦ ?_) ?_
  · rw [smul_eq_mul, ofReal_neg, show I * -↑x * t = -I*t*x by ring]
  rw [angFT_inversion hf hi hc.continuousAt]
  simp

end OAI.NumberTheory.Langlands
