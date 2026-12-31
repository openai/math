module

public import OAI.NumberTheory.Langlands.DyadicKMAPI
public import OAI.NumberTheory.Langlands.LMS.SolarDefs
public import OAI.NumberTheory.Langlands.BTIntervalCompleteness
import OAI.Geometry.Langlands.RelativeDisplacement
import OAI.NumberTheory.Langlands.LMS.ConvTail
import Mathlib.Tactic.LinearCombination

/-!
# Tightness of the dyadic powers of any centered point

This uses the dyadic KM principle on an affine version of a quantitative
convolution tail bound.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LMS
open _root_.MeasureTheory Filter BTMetric

universe u
variable {C : Ac.{u}} [Tensor C] [Rows C] (S : LMS C) {A : Row C}

namespace ConvTail

open Geometry.Langlands MeasureTheory.Langlands Probability.Langlands

private theorem tail_expr (k : ℕ) {K : ℝ} (hk : 0 ≤ K) :
    MomentExpr (fun m => tail (m k) K) := by
  refine .integral k (fun x => max (|x| - K) 0 ^ 2) (by fun_prop) ⟨1, fun x => ?_⟩
  rw [abs_of_nonneg (sq_nonneg _), one_mul]
  exact (tail_test hk).trans (le_add_of_nonneg_left zero_le_one)

private theorem q_expr (k : ℕ) : MomentExpr (fun m => q (m k)) := by
  refine .integral k (fun x => x ^ 2) (by fun_prop) ⟨1, fun x => ?_⟩
  rw [abs_of_nonneg (sq_nonneg _), one_mul]
  exact le_add_of_nonneg_left zero_le_one

private def drift (m : ℕ → Measure ℝ) := (1/2 : ℝ) * q (m 1) - q (m 0)


private theorem drift_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] (h : MemLp id 2 μ) :
    drift (dyadicConv μ) = m μ ^ 2 := by
  change 1/2 * q (convOrZero μ μ) - q μ = _
  rw [convOrZero_eq_conv, q_double h]
  ring

private theorem drift_zero (x : S A) (hx : S.Centered x) :
    drift (S.dyadicDisp x 0) = 0 := by
  rw [drift, S.dyadicDisp_one, S.mul_zero_zero, S.dyadicDisp_zero,
    q, q, integral_sq_displacement, integral_sq_displacement,
    ← dist_eq_d₂, ← dist_eq_d₂]
  rw [show dist (S.mul x x) 0 ^ 2 = _ from hx]
  ring

private theorem pow_zero (k : ℕ) : S.dyadic (0 : S A) k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change S.mul (S.dyadic _ k) (S.dyadic _ k) = _
    rw [ih]
    exact S.mul_zero_zero ..

variable [DyadicKMAPI.{u}]

private theorem bound (x : S A) (hx : S.Centered x)
    {K H : ℝ} (hk : 0 ≤ K) (hh : 0 < H) (k : ℕ) :
    H ^ 2 * (tail₂ (S.dyadic x k) 0 (2 * H)) ^ 2 ≤
      H ^ 2 * n k * (8 * (tail₂ x 0 K) ^ 2) + 80 * (n k)^2 * K^4 := by
  have hd : MomentExpr drift := ((q_expr 1).mul _).sub (q_expr 0)
  have hp : 0 ≤ 2 * H := by positivity
  let rhs (m : ℕ → Measure ℝ) :=
    H ^ 2 * n k * (8 * (tail (m 0) K + n k * drift m)) + 80 * (n k)^2 * K^4
  have hr : MomentExpr rhs :=
    ((((tail_expr 0 hk).add (hd.mul (n k))).mul 8).mul (H ^ 2 * n k)).add (.const _)
  have h : H ^ 2 * tail (S.dyadicDisp x 0 k) (2 * H) ≤ rhs (S.dyadicDisp x 0) := by
    refine S.dyadic_km_le x 0 ((tail_expr k hp).mul (H ^ 2)) hr ?_
    intro μ hμ hb
    obtain ⟨r, hr⟩ := hb
    have hi : MemLp id 2 μ := MemLp.of_bound (by fun_prop) r hr
    dsimp only [rhs]
    rw [drift_eq μ hi]
    exact estimate hi k hh hk
  unfold rhs at h
  rw [drift_zero S x hx, mul_zero, add_zero, S.dyadicDisp_zero, dyadicDisp,
    pow_zero, tail, tail, integral_tail_displacement _ _ hp, integral_tail_displacement _ _ hk]
    at h
  exact h

end ConvTail

open ConvTail

/-- Uniform L² tightness for dyadic power laws at square-root scale. -/
public theorem dyadic_tail [DyadicKMAPI.{u}] (x : S A) (hx : S.Centered x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ H : ℝ, 0 < H ∧ ∀ k : ℕ,
      tail₂ (S.dyadic x k) 0 (H * √(2 ^ k)) ≤ ε * √(2 ^ k) := by
  obtain ⟨K, hk, ht⟩ : ∃ K : ℝ, 0 < K ∧ tail₂ x 0 K ≤ ε / 4 :=
    ((eventually_gt_atTop 0).and
      ((tendsto_tail₂ x 0).eventually (ge_mem_nhds (by positivity)))).exists
  have ht' := pow_le_pow_left₀ (tail₂_nonneg ..) ht 2
  let H := √(160*K^4 / ε^2)
  have hh : 0 < H := by unfold H; positivity
  have he : H ^ 2 * ε ^ 2 = 160*K^4 := by
    unfold H
    rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ (by positivity)]
  refine ⟨2 * H, by positivity, fun k => ?_⟩
  have hn := n_pos k
  change tail₂ _ _ (2 * H * √(n k)) ≤ ε * √(n k)
  rw [mul_assoc]
  apply (sq_le_sq₀ (tail₂_nonneg ..) (by positivity)).mp
  have h := ConvTail.bound S x hx hk.le (H := H * √(n k)) (by positivity) k
  rw [mul_pow, Real.sq_sqrt hn.le]
  rw [mul_pow, Real.sq_sqrt hn.le] at h
  apply le_of_mul_le_mul_left _ (show 0 < H ^ 2 * n k by positivity)
  linear_combination h + H ^ 2 * (n k)^2 * 8 * ht' - (n k)^2 * he / 2

end OAI.NumberTheory.Langlands.LMS
