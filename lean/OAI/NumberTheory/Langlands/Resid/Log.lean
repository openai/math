module

public import OAI.Geometry.Langlands.LogFormulas.ScoreFormulas
public import OAI.NumberTheory.Langlands.Resid
public import OAI.NumberTheory.Langlands.BT.AptAPI
import OAI.Geometry.Langlands.Zoom.Growth
import OAI.Geometry.Langlands.RelativeDisplacement
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.CAT0Basic
import OAI.NumberTheory.Langlands.ScoreAlgebra

/-! Immediate properties of tangent logarithms. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.Resid

open Geometry.Langlands

open MeasureTheory Set

variable {X : Type*} [Lattice X] [Ranked X] [BT X] {o : X}
variable {R : Type*} [CompleteLattice R] [Ranked R] [CutOK R] (D : Resid o R)

public theorem law_log (x : X) : (D.log x).law = displacement o x := by
  apply Score.law_unique
  exact ⟨inferInstance, fun t => (D.rk_log x t).symm⟩

public theorem rk_score (x : X) : rk (D.log x) = rk x - rk o := by
  rw [Score2.rk_eq, Score.mean, law_log, integral_displacement]

public theorem log_shift (x : X) (a : ℝ) :
    D.log (shift x a) = shift (D.log x) a := by
  refine Score2.toScore_injective (Score.ext ?_)
  funext s
  rw [D.ge_log_shift, Score2.shift_eq, Score2.toScore_addConst, Score.ge_addConst]

public theorem gap_log_right (x : X) :
    gap (D.log x) 0 = gap x o := by
  rw [LogFormulas.gap_origin, law_log, callPayoff_displacement, shift_zero]

public theorem gap_log_left (x : X) :
    gap 0 (D.log x) = gap o x := by
  have h : rk (0 : Score2 R) = 0 := by rw [Score2.rk_eq, Score2.toScore_zero, Score.mean_zero]
  linarith [gap_sub_gap_swap o x, gap_sub_gap_swap 0 (D.log x), D.gap_log_right x, D.rk_score x]

public theorem log_origin : D.log o = 0 := by
  apply le_antisymm
  · exact gap_eq_zero.mp (by rw [gap_log_right, gap_self])
  · exact gap_eq_zero.mp (by rw [gap_log_left, gap_self])

public theorem gap_log (x y : X) :
    gap (D.log x) (D.log y) ≤ gap x y := by
  rw [gap, gap, rk_score]
  have h := rk_mono (le_inf (D.mono_log (inf_le_left (a := x) (b := y))) (D.mono_log inf_le_right))
  rw [rk_score] at h
  linarith

variable [MetricSpace X] [BTMetric X] [BT.Flat X]

public theorem log_interp (x : X) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    D.log (interp o x t) = (D.log x).scale t := by
  let := BT.cat (X := X)
  rcases ht.eq_or_lt with rfl | ht0
  · rw [interp_zero, log_origin]
    exact Score2.toScore_injective (Score.scale_zero _).symm
  symm
  apply eq_of_le_of_rk_ge
  · intro s
    rw [Score2.toScore_scale, Score.ge_scale _ ht0, ge_log, ge_log]
    apply D.mono_image
    change _ ⊓ _ ≤ _ ⊓ _
    refine le_inf inf_le_left ?_
    rw [le_shift_iff, neg_neg]
    simpa [mul_div_cancel₀ s ht0.ne'] using Zoom.prefix_interp o x (s / t) ht ht'
  · rw [rk_score, BT.rk_interp _ _ ht ht', Score2.rk_eq, Score2.toScore_scale,
      Score.mean_scale _ ht, ← Score2.rk_eq, rk_score]
    linarith

end OAI.NumberTheory.Langlands.Resid
