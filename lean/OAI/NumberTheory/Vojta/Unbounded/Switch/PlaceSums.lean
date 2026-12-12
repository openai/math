module

public import OAI.NumberTheory.Transcendence.Arith.Gauge.NFLaws
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Defs
import OAI.NumberTheory.ABC.HeightBounds

/-! Sums over places and scalar height.
Compare `OAI.NumberTheory.Transcendence.CurvePeriods.Marks.mean_eq_sum`
(sums over subtype) and `OAI.NumberTheory.Vojta.Geometry.Boundary.hasMean_pos_logv` (over ℚ). -/

public section

namespace OAI.NumberTheory.Vojta.Unbounded.Switch

open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height

variable {K : Type*} [Field K] [NumberField K]

lemma hasMean_log_one (x : K) :
    HasMean (fun v : Place K => Real.log (max (v.abv x) 1)) (height x) := by
  simpa only [map_one, div_one] using OAI.NumberTheory.ABC.hasMean_height_div x 1

lemma hasMean_of_support {S : Finset (Place K)} {f : Place K → ℝ} (h : ∀ v ∉ S, f v = 0) :
    HasMean f (∑ v ∈ S, v.weight * f v) := by
  constructor
  · rw [light_place]
    exact S.finite_toSet.subset fun v hv => by_contra fun hs => hv (h v hs)
  · rw [mean_place]
    exact finsum_eq_sum_of_support_subset _ fun v hv =>
      by_contra fun hs => hv (mul_eq_zero_of_right _ (h v hs))

lemma sum_le_hasMean {f : Place K → ℝ} {r : ℝ}
    (hf : HasMean f r) (h : ∀ v, 0 ≤ f v) (S : Finset (Place K)) :
    ∑ v ∈ S, v.weight * f v ≤ r := by
  rw [← hf.eq]
  rw [← hf.light.hasSum.tsum_eq]
  exact hf.light.hasSum.summable.sum_le_tsum S (fun v _ => mul_nonneg v.weight_pos.le (h v))

end OAI.NumberTheory.Vojta.Unbounded.Switch
