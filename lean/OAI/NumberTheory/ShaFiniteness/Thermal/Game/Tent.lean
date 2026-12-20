module

public import OAI.NumberTheory.ShaFiniteness.Thermal.Core
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
## Scalar kernel

Integrating the optimal scalar test produces the moment of a displacement.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Thermal
open Real MeasureTheory Set

variable (p : Param)

/-- Integrand for the pair of scalar scores `x`, `y`. -/
def tent (x y z : ℝ) := min (exp ((z-x) / ρ p)) (exp ((y-z) / θ p))

lemma tent_nn (x y z : ℝ) : 0 ≤ tent p x y z :=
  le_min (exp_pos _).le (exp_pos _).le

lemma exponents_sub (x y z : ℝ) :
    (y-z) / θ p - (z-x) / ρ p = K p * (ρ p * y + θ p * x - z) := by
  have h : K p = 1 / ρ p + 1 / θ p := rfl
  linear_combination -y * (K_ρ p) - x * (K_θ p) + z * h

lemma tent_left {x y z : ℝ} (h : z ≤ ρ p * y + θ p * x) :
    tent p x y z = exp ((z-x) / ρ p) := by
  apply min_eq_left (exp_le_exp.mpr (sub_nonneg.mp ?_))
  rw [exponents_sub]
  exact mul_nonneg (K_pos p).le (sub_nonneg.mpr h)

lemma tent_right {x y z : ℝ} (h : ρ p * y + θ p * x ≤ z) :
    tent p x y z = exp ((y-z) / θ p) := by
  apply min_eq_right (exp_le_exp.mpr (sub_nonpos.mp ?_))
  rw [exponents_sub]
  exact mul_nonpos_of_nonneg_of_nonpos (K_pos p).le (sub_nonpos.mpr h)

lemma integral_tent_zero : ∫ z, tent p 0 0 z = 1 := by
  have hl : EqOn (tent p 0 0) (fun z => exp ((ρ p)⁻¹ * z)) (Iic 0) := by
    intro z hz
    rw [tent_left p (by simpa using hz)]; ring_nf
  have hr : EqOn (tent p 0 0) (fun z => exp (-(θ p)⁻¹ * z)) (Ioi 0) := by
    intro z hz
    rw [tent_right p (by simpa using (mem_Ioi.mp hz).le)]; ring_nf
  have hρ := inv_pos.mpr (ρ_pos p)
  have hθ := neg_neg_of_pos (inv_pos.mpr (θ_pos p))
  rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi,
    setIntegral_congr_fun measurableSet_Iic hl, setIntegral_congr_fun measurableSet_Ioi hr,
    integral_exp_mul_Iic hρ, integral_exp_mul_Ioi hθ]
  · simpa using ρ_add_θ p
  · exact (integrableOn_exp_mul_Iic hρ _).congr_fun hl.symm measurableSet_Iic
  · exact (integrableOn_exp_mul_Ioi hθ _).congr_fun hr.symm measurableSet_Ioi

lemma tent_shift (x y z : ℝ) :
    tent p x y (z + (ρ p * y + θ p * x)) = exp (y-x) * tent p 0 0 z := by
  rw [tent, tent, mul_min_of_nonneg _ _ (exp_pos _).le, ← exp_add, ← exp_add]
  have := ρ_pos p
  have := θ_pos p
  congr 2
  · field_simp
    linear_combination x * (ρ_add_θ p)
  · field_simp
    linear_combination -y * (ρ_add_θ p)

lemma integral_tent (x y : ℝ) : ∫ z, tent p x y z = exp (y-x) := by
  rw [← integral_add_right_eq_self _ (ρ p * y + θ p * x)]
  simp_rw [tent_shift]
  rw [integral_const_mul, integral_tent_zero, mul_one]

lemma integrable_tent (x y : ℝ) : Integrable (tent p x y) := by
  by_contra h
  exact (exp_pos _).ne' ((integral_tent p x y).symm.trans (integral_undef h))

end OAI.NumberTheory.ShaFiniteness.Thermal
