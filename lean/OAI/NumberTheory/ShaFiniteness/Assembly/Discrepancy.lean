module

public import OAI.NumberTheory.ShaFiniteness.Assembly.Threshold
public import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Averaged cut discrepancy
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

namespace Assembly
open OAI.NumberTheory.HeckeWeil.AR MeasureTheory Finset
open scoped BigOperators

private lemma young (a b : ℝ) :
    a * b ≤ a ^ 2 / 1e301 + 1e301 * b ^ 2 := by
  linarith only [sq_nonneg (a - 5e300 * b), sq_nonneg b]

lemma discrepancy {ι : Type*} {e : Finset ι} (he : e.Nonempty)
    {u : Param} {s : ℝ} (hs : 0 < s) (I : Set ℝ)
    {X : ι → Type*} [∀ i, Flags (X i)] [∀ i, CutTheory (X i)]
    (bound : ∀ i, rate (X i) ≤ s * u.P)
    {x y : (i : ι) → X i}
    (h : (𝔼 i ∈ e, dist (x i) (y i) ^ 2) ≤ s * u.P / u.L ^ (0.01 : ℝ)) :
    SmallIntegral I (fun t => ∑ i ∈ e, dist (cut (x i) t) (cut (y i) t))
      (e.card * (s * u.P / 1e300)) := by
  have j := integrable_finsetSum e (fun i _ => integrable_dist_cut (x i) (y i))
  refine ⟨j.integrableOn, (setIntegral_le_integral j (.of_forall fun _ =>
    Finset.sum_nonneg fun _ _ => dist_nonneg)).trans ?_⟩
  rw [integral_finsetSum _ (fun i _ => integrable_dist_cut ..)]
  apply le_trans (b := ∑ i ∈ e, (s * u.P / 1e301 + 1e301 * dist (x i) (y i) ^ 2))
  · refine sum_le_sum fun i _ => ?_
    rw [integral_dist_cut]
    refine (d1_le ..).trans ((young ..).trans ?_)
    rw [Real.sq_sqrt rate_nonneg]
    gcongr
    exact bound i
  · rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    have : 0 < (e.card : ℝ) := by exact_mod_cast he.card_pos
    rw [expect_eq_sum_div_card, div_le_iff₀ this] at h
    money

end Assembly
end OAI.NumberTheory.ShaFiniteness
