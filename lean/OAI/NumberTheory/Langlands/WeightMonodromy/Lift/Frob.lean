module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.Approx
import Mathlib.NumberTheory.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Bootstrapping approximation by Frobenius

Approximating a bounded scalar function to precision `p^(-n)` by
approximating a high root to precision `p^(-1)`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Lift

open Filter Polynomial

variable {p : ℕ} [Fact p.Prime]

lemma radius_small (p : ℕ) [Fact p.Prime] (A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h : ℕ in atTop, A * radius p h < ε := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (prime_inv_pos p).le (prime_inv_lt p)).const_mul A
  rw [mul_zero] at ht
  exact ht.eventually (gt_mem_nhds hε)

lemma frob_close {x y : Cp p} (hx : ‖x‖ ≤ 1) (h : dist x y ≤ radius p 1) (n : ℕ) :
    dist (x ^ (p ^ n)) (y ^ (p ^ n)) ≤ radius p (n + 1) := by
  let a : O p := ⟨x, hx⟩
  let b : O p := ⟨y, norm_chain (h.trans (radius_le_one ..)) hx⟩
  rw [dist_eq_norm] at h
  have h' : (p : O p) ^ 1 ∣ a - b := pow_dvd.mpr h
  rw [pow_one] at h'
  have h'' := pow_dvd.mp (dvd_sub_pow_of_dvd_sub h' n)
  simpa [a, b, dist_eq_norm] using h''

lemma approx_by_frob {c : ℕ} {f : Tube p → Cp p}
    (hf : ∀ y, ‖f y‖ ≤ 1)
    (ha : ∀ n : ℕ, ∀ᶠ m : Model p in atTop,
      ∃ P : (Cp p)[X], ∀ y : Tube p, c ≤ y.h → ∀ v, y.Fits m v →
        ∃ x : Cp p, ‖x‖ ≤ 1 ∧ f y = x ^ (p ^ n) ∧ dist x (P.eval v) ≤ radius p 1) :
    Approx c f := by
  refine ⟨⟨1, hf⟩, fun ε hε => ?_⟩
  obtain ⟨n, hn⟩ := (radius_small p 1 hε).exists
  rw [one_mul] at hn
  filter_upwards [ha n] with _ ⟨P, hP⟩
  refine ⟨P ^ (p ^ n), fun y hy v hv => ?_⟩
  obtain ⟨x, hx, eq, hd⟩ := hP y hy v hv
  rw [eq, eval_pow]
  exact (frob_close hx hd n).trans ((radius_strictAnti p (Nat.lt_succ_self n)).trans hn).le

end OAI.NumberTheory.Langlands.WeightMonodromy.Lift
