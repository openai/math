module

public import OAI.NumberTheory.Langlands.CAT0Ray
import OAI.NumberTheory.Langlands.CAT0Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Detecting tails of rays
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Tits

open _root_.Filter

variable {X : Type*} [MetricSpace X] [CAT0 X]

/-- Recognition at a single point, from lengths out to an unbounded tail of points.
The distances from `x` to tail points need only be bounded from below. -/
lemma at_tail (ξ : Tits X) {x y : X} {t d C : ℝ}
    (ht : 0 ≤ t) (hxy : dist x y ≤ t*d)
    {o : X} (h : ∃ᶠ u in atTop, ∃ z : X, u*d ≤ dist x z ∧
      dist y z ≤ (u-t)*d ∧ dist z (ξ.ray o u) ≤ C) :
    ξ.ray x t = y := by
  symm
  rw [← dist_eq_zero]
  refine le_antisymm ?_ dist_nonneg
  have hm : Tendsto (fun u => t * (C + dist o x) / u) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine ge_of_tendsto_of_frequently hm ?_
  refine ((h.and_eventually (eventually_gt_atTop t))).mono ?_
  rintro u ⟨⟨z,hxz,hyz,hz⟩,htu⟩
  have hu := ht.trans_lt htu
  have ha := div_nonneg ht hu.le
  have hb := (div_le_one hu).mpr htu.le
  have hy : y = interp x z (t/u) := by
    apply eq_interp ha hb
    · rw [dist_comm]
      refine hxy.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hxz ha))
      exact le_of_eq (by field_simp)
    · refine hyz.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hxz (sub_nonneg.mpr hb)))
      exact le_of_eq (by field_simp)
  rw [hy, ← ξ.interp_ray_div _ ht htu.le]
  apply (dist_interp_interp_le _ _ _ _ ha hb).trans
  rw [dist_self, mul_zero, zero_add, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((dist_triangle ..).trans (add_le_add hz (ξ.ray_dist_le ..))) ht) hu.le


end OAI.NumberTheory.Langlands.Tits
