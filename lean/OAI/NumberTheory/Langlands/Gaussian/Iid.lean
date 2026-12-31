module

public import OAI.NumberTheory.Langlands.SquareChain
public import Mathlib.MeasureTheory.Measure.LevyConvergence

/-!
# Dyadic i.i.d. CLT
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace OAI.NumberTheory.Langlands


namespace Gaussian

variable {μ : ℕ → Measure ℝ}

lemma centered_iid (h : ∀ n, μ (n + 1) = μ n ∗ μ n) (h0 : IsCenteredL2 (μ 0)) (n : ℕ) :
    IsCenteredL2 (μ n) := by
  induction n with
  | zero => exact h0
  | succ n ih =>
    rw [h]
    exact ih.conv ih

lemma variance_iid (h : ∀ n, μ (n + 1) = μ n ∗ μ n) (h0 : IsCenteredL2 (μ 0)) (n : ℕ) :
    variance id ((μ n).map ((√(2 ^ n))⁻¹ * ·)) = variance id (μ 0) := by
  have hc := centered_iid h h0
  have : variance id (μ n) = 2 ^ n * variance id (μ 0) := by
    induction n with
    | zero => simp
    | succ n ih => rw [h, (hc n).variance_conv (hc n), ih, pow_succ]; ring
  rw [IsCenteredL2.variance_scale, this, inv_pow, Real.sq_sqrt (by positivity),
    inv_mul_cancel_left₀ (by positivity)]

lemma dyadic_iid (h : ∀ n, μ (n + 1) = μ n ∗ μ n) (h0 : IsCenteredL2 (μ 0)) :
    Tendsto (fun n ↦ (⟨(μ n).map ((√(2 ^ n))⁻¹ * ·), ((centered_iid h h0 n).scale _).prob⟩ :
      ProbabilityMeasure ℝ)) atTop
      (@nhds (ProbabilityMeasure ℝ) _
        ⟨gaussianReal 0 (variance id (μ 0)).toNNReal, inferInstance⟩) := by
  have hp := fun n ↦ (centered_iid h h0 n).prob
  have hc (s : ℝ) (n : ℕ) : charFun (μ n) s = charFun (μ 0) s ^ (2 ^ n) := by
    induction n with
    | zero => simp
    | succ n ih => rw [h, charFun_conv, ih, pow_succ, pow_mul, sq]
  let ν (n : ℕ) := (μ 0).map ((√(2 ^ n))⁻¹ * ·)
  have ht : DyadicTail ν := by
    refine .of_scaled h0.memLp (fun n ↦ ?_)
    unfold ν
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    have hh : √(2 ^ n) ≠ 0 := by positivity
    simp [Function.comp_def, hh]
  have hv (n : ℕ) : 2 ^ n * variance id (ν n) = variance id (μ 0) := by
    unfold ν
    rw [IsCenteredL2.variance_scale, inv_pow, Real.sq_sqrt (by positivity),
      mul_inv_cancel_left₀ (by positivity)]
  refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr fun t ↦ ?_
  refine (dyadic_clt (μ := ν) (fun n ↦ h0.scale _) ht (v := variance id (μ 0)) ?_ t).congr
    (fun n ↦ ?_)
  · simp [hv]
  · change charFun (ν n) t ^ (2 ^ n) = charFun ((μ n).map _) t
    unfold ν
    rw [charFun_map_mul, charFun_map_mul, ← hc]

end Gaussian

end OAI.NumberTheory.Langlands
