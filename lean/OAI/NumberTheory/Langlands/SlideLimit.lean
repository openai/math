module

public import OAI.NumberTheory.Langlands.CAT0Line
import OAI.NumberTheory.Langlands.CAT0Basic
import Mathlib.Topology.Algebra.Order.Field

/-! # Slide by interpolation toward far points of a line -/

public section
namespace OAI.NumberTheory.Langlands

open _root_.Filter Topology

variable {X : Type*} [MetricSpace X] [CAT0 X] {f : ℝ → X} {r : ℝ}

theorem Tits.interp_ray_inv (ξ : Tits X) (x : X) {t : ℝ} (ht : 0 ≤ t) (hr : 1 ≤ r) :
    interp x (ξ.ray x (t*r)) r⁻¹ = ξ.ray x t := by
  rcases ht.eq_or_lt with rfl | ht'
  · simp
  rw [show r⁻¹ = t / (t*r) by rw [div_mul_eq_div_div, div_self ht'.ne', one_div]]
  exact ξ.interp_ray_div x ht (le_mul_of_one_le_right ht hr)

theorem interp_slide_inv (f : ℝ → X) (x : X) (t) (hr : 1 ≤ r) :
    interp x (slide f x (t*r)) r⁻¹ = slide f x t := by
  have hp : 0 ≤ r := zero_le_one.trans hr
  rcases le_total 0 t with h|h
  · rw [slide_nonneg _ _ (mul_nonneg h hp), slide_nonneg _ _ h, Tits.interp_ray_inv _ _ h hr]
  · obtain ⟨s,rfl⟩ : ∃ s, t = -s := ⟨-t, by simp⟩
    have hs := neg_nonpos.mp h
    rw [neg_mul, slide_neg _ _ (mul_nonneg hs hp), slide_neg _ _ hs, Tits.interp_ray_inv _ _ hs hr]

namespace IsGeoLine

variable [CompleteSpace X]

theorem dist_interp_slide_le (hf : IsGeoLine f) (x : X) (t) (hr : 1 ≤ r) :
    dist (interp x (f (t*r)) r⁻¹) (slide f x t) ≤ r⁻¹ * dist x (f 0) := by
  rw [← interp_slide_inv _ _ _ hr, dist_comm]
  have hp := inv_nonneg.mpr (zero_le_one.trans hr)
  apply (dist_interp_interp_le _ _ _ _ hp (inv_le_one_of_one_le₀ hr)).trans
  rw [dist_self, mul_zero, zero_add]
  apply mul_le_mul_of_nonneg_left _ hp
  simpa [hf.slide_line] using dist_slide_le f x (f 0) (t*r)

theorem tendsto_interp_slide (hf : IsGeoLine f) (x : X) (t) :
    Tendsto (fun r => interp x (f (t*r)) r⁻¹) atTop (𝓝 (slide f x t)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg)
    ((eventually_ge_atTop 1).mono fun _ h => hf.dist_interp_slide_le x t h) ?_
  simpa using tendsto_inv_atTop_zero.mul_const (dist x (f 0))

end IsGeoLine
end OAI.NumberTheory.Langlands
