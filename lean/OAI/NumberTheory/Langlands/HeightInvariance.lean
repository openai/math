module

public import OAI.NumberTheory.Langlands.Tensor.Sums
public import OAI.NumberTheory.Langlands.PlacesRestrict
import OAI.NumberTheory.Langlands.WeightSum
import OAI.NumberTheory.Langlands.Place.ProductFormula

/-! # Invariance and nonnegativity of height -/

noncomputable section

public section

namespace OAI.NumberTheory.Langlands

variable {K L α : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Finite α]

namespace Place

open Tensor

/-- Product formula (log, weight normalization). -/
theorem finsum_weight_log (x : K) :
    ∑ᶠ v : Place K, v.weight * Real.log (v.abv x) = 0 := by
  by_cases hx : x = 0
  · simp [hx]
  have h := congrArg Real.log (product_formula_real hx)
  simp_rw [coe_modulus,norm_algebraMap] at h
  rw [Real.log_finprod (by intro v; exact pow_pos (v.abv.pos hx) _),
    Real.log_one] at h
  simp_rw [Real.log_pow] at h
  simp_rw [weight, div_mul_eq_mul_div, div_eq_mul_inv]
  rw [← finsum_mul, h, zero_mul]

theorem logF_scalar (v : Place K) (x) :
    v.logF (fun _ : Unit => x) = Real.log (v.abv x) := by
  by_cases hx : x = 0
  · simp only [hx,map_zero,Real.log_zero]
    exact v.logF_zero
  rw [logF_eq, Tariff.vec_eq, soft_singleton _ _ (), v.tariff_charge' hx]
  rfl

theorem logF_smul (v : Place K) {x} {t : α → K} (hx : x ≠ 0) (ht : t ≠ 0) :
    v.logF (fun i => x * t i) = Real.log (v.abv x) + v.logF t := by
  rw [logF_eq,Tariff.vec_smul,v.tariff_charge' hx,v.tariff_vec ht,← WithBot.coe_add]
  rfl

theorem compatible_tariffAt (w : Place L) (f : K →+* L) (c) (hc) :
    ((w.restrict f).tariffAt c hc).Compatible (w.tariffAt c hc) f :=
  Tariff.compatible_of_abs' (by simp) (by simp [abv_restrict])

theorem logF_comp (w : Place L) (f : K →+* L) (t : α → K) :
    w.logF (f ∘ t) = (w.restrict f).logF t := by
  rw [logF_eq,logF_eq,tariff,(w.compatible_tariffAt f 1 zero_lt_one).vec]
  rfl

end Place

namespace Tensor

theorem height_scalar (x : K) :
    height (fun _ : Unit => x) = 0 := by
  simp [height, Place.logF_scalar, Place.finsum_weight_log]

theorem _root_.OAI.NumberTheory.Langlands.Place.hasSum_weight_log (x : K) :
    HasSum (fun v : Place K => v.weight * Real.log (v.abv x)) 0 := by
  simpa only [Place.logF_scalar,height_scalar] using hasSum_height (fun _ : Unit => x)

theorem height_smul {x : K} (hx : x ≠ 0) (t : α → K) :
    height (fun i => x * t i) = height t := by
  by_cases ht : t = 0
  · rw [show (fun i => x * t i) = t by ext; simp [ht]]
  have h := hasSum_height (fun i => x * t i)
  simp only [fun v : Place K => v.logF_smul hx ht, mul_add] at h
  simpa only [zero_add] using h.unique ((Place.hasSum_weight_log x).add (hasSum_height t))

theorem height_nonneg (t : α → K) : 0 ≤ height t := by
  by_cases ht : t = 0
  · simp [ht]
  obtain ⟨a,ha⟩ := Function.ne_iff.mp ht
  exact hasSum_le (fun v => mul_le_mul_of_nonneg_left
    (v.log_le_logF a ha) v.weight_pos.le)
    (Place.hasSum_weight_log (t a)) (hasSum_height t)

theorem height_comp (f : K →+* L) (t : α → K) :
    height (f ∘ t) = height t := by
  apply HasSum.unique _ (hasSum_height t)
  convert! (hasSum_height (f ∘ t)).tsum_fiberwise (fun w => w.restrict f) using 1
  ext v
  rw [show (fun w => w.restrict f) ⁻¹' ({v} : Set (Place K)) = (v.over f : Set (Place L)) from
      Set.ext fun w => (w.mem_over f v).symm, tsum_fintype]
  rw [← v.sum_weight_over f, Finset.sum_mul]
  rw [← Finset.sum_attach (v.over f)]
  refine Finset.sum_congr (by simp) (fun w _ => ?_)
  rw [Place.logF_comp,(w.val.mem_over f v).mp w.property]

end Tensor
end OAI.NumberTheory.Langlands
