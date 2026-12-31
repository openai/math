module

public import OAI.NumberTheory.Langlands.Place.Weight
import OAI.NumberTheory.Langlands.Place.ProductFormula

/-!
# Product formula in weighted logarithmic form
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands


namespace Place

open Filter

variable {K : Type} [Field K] [NumberField K]

lemma tsum_weight_log_abv (x : K) :
    ∑' v : Place K, v.weight * Real.log (v.abv x) = 0 := by
  by_cases hx : x = 0
  · simp [hx]
  let h (v : Place K) := (modulus v.Comp (algebraMap K _ x) : ℝ)
  have hf : (Function.mulSupport h).Finite := eventually_cofinite.mp <|
    (eventually_modulus_eq_one hx).mono fun v hv ↦ by simp [h,hv]
  have hn (v : Place K) : h v ≠ 0 := by
    simp [h,coe_modulus,norm_algebraMap,hx]
  have hw (v : Place K) : v.weight * Real.log (v.abv x) =
      Real.log (h v) / Module.finrank ℚ K := by
    rw [weight,div_mul_eq_mul_div]
    simp only [h,coe_modulus,norm_algebraMap,Real.log_pow]
  have q : ∑' v : Place K, Real.log (h v) = 0 := by
    rw [tsum_eq_sum (s := hf.toFinset),
      ← Real.log_prod (fun v _ ↦ hn v), ← finprod_eq_prod h hf, product_formula_real hx,
      Real.log_one]
    intro v hv
    rw [show h v = 1 by simpa using hv, Real.log_one]
  simp only [hw,tsum_div_const,q,zero_div]

end Place

end OAI.NumberTheory.Langlands
