module

public import OAI.NumberTheory.Langlands.Uniformizer
import OAI.NumberTheory.Langlands.PadicIndices
import OAI.NumberTheory.Langlands.LocalFieldFundamentalIdentity

/-!
# Nonarchimedean modulus via valuation
-/

public section

namespace OAI.NumberTheory.Langlands

open scoped NNReal

variable (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

private theorem modulus_unif_aux (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] K] [NormSMulClass ℚ_[p] K] :
    (modulus K (uniformizer K) : ℝ) = (resCard K : ℝ)⁻¹ := by
  rw [coe_modulus, absDegree_eq_padic_finrank p K, ← ramIndex_mul_resDegree, pow_mul,
    ← norm_uniformizer_eq, norm_uniformizer_padic, resCard_eq_pow ℚ_[p] K, resCard_padic,
    Nat.cast_pow, inv_pow]

theorem coe_modulus_uniformizer :
    (modulus K (uniformizer K) : ℝ) = (resCard K : ℝ)⁻¹ :=
  letI := resAlgebra K
  modulus_unif_aux K (resChar K).val

@[simp] theorem modulus_uniformizer :
    modulus K (uniformizer K) = (resCard K : ℝ≥0)⁻¹ := by
  rw [← NNReal.coe_inj, NNReal.coe_inv, NNReal.coe_natCast]
  exact coe_modulus_uniformizer K

variable {K}

theorem IsUnif.modulus_eq {π : K} (h : IsUnif π) :
    modulus K π = (resCard K : ℝ≥0)⁻¹ := by
  rw [← modulus_uniformizer, ← NNReal.coe_inj, coe_modulus, coe_modulus, h.norm_eq]

theorem modulus_eq_zpow {x : K} (hx : x ≠ 0) :
    modulus K x = (resCard K : ℝ≥0) ^ (-ordInt x) := by
  rw [zpow_neg, ← inv_zpow, ← modulus_uniformizer, ← map_zpow₀,
    ← NNReal.coe_inj, coe_modulus, coe_modulus, (isUnif_uniformizer K).norm_eq_zpow hx,
    norm_zpow]

theorem coe_modulus_eq_zpow {x : K} (hx : x ≠ 0) :
    (modulus K x : ℝ) = (resCard K : ℝ) ^ (-ordInt x) := by
  rw [modulus_eq_zpow hx, NNReal.coe_zpow, NNReal.coe_natCast]

end OAI.NumberTheory.Langlands
