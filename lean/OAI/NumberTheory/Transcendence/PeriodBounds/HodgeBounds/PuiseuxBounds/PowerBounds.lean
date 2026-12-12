module

public import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.Algebra.Ring.GeomSum
import OAI.Algebra.IntegerPolynomialEncoding

/-!
# Uniform power estimate

Helper moved out of OarsSweep.
Credits also to related estimates; reusing this core to consolidate proofs:
compare LocalEstimates.Ink.Rank.Descent.pow_difference, CurvePeriods.Approx.pow_difference_bound,
Deep.Gauss.Lift, Wind.pow_sub_one (older proof versions).
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds.Oars

variable (B : Type*) [NormedCommRing B]

/-- Cost λ to run a finite sum bound on up to N terms. -/
def Pays (N : ℕ) (t : ℝ) : Prop :=
  1 ≤ t ∧ (N ≤ t ∨ IsUltrametricDist B)

variable {B} {N : ℕ} {t : ℝ}

lemma Pays.sum (h : Pays B N t) {I : Type} {u : ℝ} {f : I → B} {s : Finset I}
    (sn : s.card ≤ N) (u0 : 0 ≤ u) (hf : ∀ i ∈ s, ‖f i‖ ≤ u) :
    ‖∑ i ∈ s, f i‖ ≤ t*u := by
  rcases h.2 with ht|ht
  · exact OAI.Algebra.norm_sum_le_card_mul ((Nat.cast_le.mpr sn).trans ht) u0 hf
  · exact (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg u0 hf).trans
      (le_mul_of_one_le_left u0 h.1)

variable [NormOneClass B]

lemma Pays.diff (h : Pays B N t) {r : ℝ} (r0 : 0 ≤ r)
    {x y : B} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r)
    {n : ℕ} (hn : n ≤ N) :
    ‖x^n - y^n‖ ≤ t * r^(n-1) * ‖x-y‖ := by
  rw [← geom_sum₂_mul]
  refine (norm_mul_le ..).trans (mul_le_mul_of_nonneg_right
    (h.sum (by simpa) (by positivity) ?_) (norm_nonneg _))
  intro i hi
  simp only [Finset.mem_range] at hi
  rw [show r ^ (n-1) = r^i * r^(n-1-i) from (by rw [← pow_add]; congr 1; omega)]
  refine (norm_mul_le ..).trans ?_
  gcongr <;> exact (norm_pow_le ..).trans (by gcongr)

variable [IsUltrametricDist B]

lemma diff_ultra {x y : B} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) (n : ℕ) :
    ‖x ^ n - y ^ n‖ ≤ r ^ (n-1) * ‖x-y‖ := by
  simpa using Pays.diff (t := 1) ⟨le_rfl, .inr inferInstance⟩
    ((norm_nonneg _).trans hx) hx hy (le_refl n)

/-- Routing for Deep.Gauss.Lift pow_sub_le (Golf). -/
lemma diff_one {x y : B} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (n : ℕ) :
    ‖x ^ n - y ^ n‖ ≤ ‖x - y‖ := by
  simpa using diff_ultra hx hy n

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds.Oars
