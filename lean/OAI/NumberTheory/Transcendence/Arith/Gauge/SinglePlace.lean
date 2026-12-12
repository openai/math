module

public import OAI.NumberTheory.Transcendence.Arith.Gauge.NFLaws
import OAI.NumberTheory.Transcendence.Arith.Place.Product

/-!
# Estimates singled out from an adelic mean

In particular, lower bounds from upper bounds via the product formula.
-/

public section

namespace OAI.NumberTheory.Transcendence.Arith

open Real

variable {K : Type*} [Field K] [NumberField K]

namespace Gauge

variable {E : Place K → ℝ} {m : ℝ}

lemma HasMean.single_le (h : HasMean E m) (hE : ∀ v, 0 ≤ E v) (v : Place K) :
    v.weight * E v ≤ m := by
  rw [← h.2]
  exact le_hasSum h.1.hasSum v (fun w _ ↦ mul_nonneg w.weight_pos.le (hE w))

lemma HasMean.lower_bound (h : HasMean E m) {x : K}
    (hle : ∀ v, v.abv x ≤ exp (E v)) (hx : x ≠ 0) (v : Place K) :
    exp (E v - m / v.weight) ≤ v.abv x := by
  rw [← le_log_iff_exp_le (v.abv.pos hx), sub_le_comm, le_div_iff₀' v.weight_pos]
  have hs := h.sub (hasMean_log x)
  rw [sub_zero] at hs
  exact hs.single_le
    (fun w ↦ sub_nonneg.mpr ((log_le_iff_le_exp (w.abv.pos hx)).mpr (hle w))) v

end Gauge

lemma Place.abv_intCast_le (v : Place K) (z : ℤ) : v.abv z ≤ ‖z‖ := by
  rw [← Place.norm_algebraMap, map_intCast]
  simpa using norm_zsmul_le z (1 : v.Completion)

open Gauge in
lemma Place.one_le_abv_intCast_mul (v : Place K) {z : ℤ} (hz : z ≠ 0) :
    1 ≤ v.abv z * ‖z‖ := by
  have h1 : 1 ≤ ‖z‖ := by
    rw [Int.norm_eq_abs]
    exact_mod_cast (show 1 ≤ |z| by have := abs_pos.mpr hz; omega)
  have hp : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hu (w : Place ℚ) : w.abv z ≤ exp (arch w (log ‖z‖)) := by
    by_cases hw : Gauge.IsArch w
    · rw [arch_eq hw, exp_log hp]
      exact w.abv_intCast_le z
    · rw [arch_eq_zero hw, exp_zero]
      exact (w.isNonarchimedean hw).apply_intCast_le_one (by simp) (map_one _) w.abv.map_neg
  have hl := (hasMean_arch _).lower_bound hu (by exact_mod_cast hz)
    (v.comap (algebraMap ℚ K))
  rw [Place.rat_weight, div_one, exp_sub, exp_log hp, div_le_iff₀ hp,
    Place.abv_comap, map_intCast] at hl
  exact (Real.one_le_exp (Gauge.arch_nonneg _ (log_nonneg h1))).trans hl

end OAI.NumberTheory.Transcendence.Arith
