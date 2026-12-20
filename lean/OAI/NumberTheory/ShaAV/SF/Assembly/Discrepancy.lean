module

public import OAI.NumberTheory.ShaAV.SF.Assembly.Threshold
public import Mathlib.Algebra.Order.BigOperators.Expect

/- Modified from ShaFiniteness.Assembly.Discrepancy; see also credits in ShaFiniteness. -/

/-!
# Averaged cut discrepancy
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

namespace Assembly
open OAI.NumberTheory.HeckeWeil.AR MeasureTheory Finset
open scoped BigOperators

private lemma youngV {r : ℝ} (hr : 0 < r) (a b : ℝ) :
    a * b ≤ a ^ 2 / r + r * b ^ 2 := by
  rw [← sub_le_iff_le_add, le_div_iff₀ hr]
  linarith only [sq_nonneg (a - r*b/2), sq_nonneg (r*b)]

lemma discrepancyV {ι : Type*} {e : Finset ι} (he : e.Nonempty)
    {u : ParamV} {s : ℝ} (hs : 0 < s) (I : Set ℝ)
    {X : ι → Type*} [∀ i, Flags (X i)] [∀ i, CutTheory (X i)]
    (bound : ∀ i, rate (X i) ≤ s * u.P)
    {x y : (i : ι) → X i}
    (h : (𝔼 i ∈ e, dist (x i) (y i) ^ 2) ≤ s * u.P / u.L ^ (0.01 : ℝ)) :
    SmallIntegral I (fun t => ∑ i ∈ e, dist (cut (x i) t) (cut (y i) t))
      (e.card * (s * u.P / (u.Y : ℝ) ^ 20)) := by
  have j := integrable_finsetSum e (fun i _ => integrable_dist_cut (x i) (y i))
  refine ⟨j.integrableOn, (setIntegral_le_integral j (.of_forall fun _ =>
    Finset.sum_nonneg fun _ _ => dist_nonneg)).trans ?_⟩
  rw [integral_finsetSum _ (fun i _ => integrable_dist_cut ..)]
  have hr : 0 < (u.Y : ℝ) ^ 21 := by money
  apply le_trans (b := ∑ i ∈ e,
    (s * u.P / (u.Y : ℝ) ^ 21 + (u.Y : ℝ) ^ 21 * dist (x i) (y i) ^ 2))
  · refine sum_le_sum fun i _ => ?_
    rw [integral_dist_cut]
    refine (d1_le ..).trans ((youngV hr ..).trans ?_)
    rw [Real.sq_sqrt rate_nonneg]
    gcongr
    exact bound i
  · rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    have : 0 < (e.card : ℝ) := by exact_mod_cast he.card_pos
    rw [expect_eq_sum_div_card, div_le_iff₀ this] at h
    money

end Assembly
end OAI.NumberTheory.ShaFiniteness
