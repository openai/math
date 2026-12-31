module

public import OAI.NumberTheory.Langlands.LocalChar.Exponent
public import OAI.NumberTheory.Langlands.LocalFieldArch
public import OAI.NumberTheory.Langlands.ContinuousMonoidHom.ContinuousMonoidHomApply

/-!
# Characters at infinity
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LocalChar

variable (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsArch K]

/-- Phase character using the chosen complex embedding. -/
def phase : LocalChar K where
  toFun x := Units.mk0 (archEmb K x / ‖(x : K)‖) (div_ne_zero
    ((map_ne_zero_iff _ (archEmb K).injective).mpr x.ne_zero)
    (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr x.ne_zero)))
  map_one' := Units.ext (by simp)
  map_mul' _ _ := Units.ext (by simp [mul_div_mul_comm])
  continuous_toFun := Units.isEmbedding_val₀.continuous_iff.mpr
    (((continuous_archEmb K).comp Units.continuous_val).div
      (Complex.continuous_ofReal.comp Units.continuous_val.norm)
      (fun x ↦ Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr x.ne_zero)))

/-- Character parametrization: integral phase weight and normalized exponent. -/
def arch (m : ℤ) (s : ℂ) : LocalChar K :=
  phase K ^ m * normPow K s

theorem arch_add (m n : ℤ) (s t : ℂ) :
    arch K (m+n) (s+t) = arch K m s * arch K n t := by
  rw [arch, zpow_add, normPow_add]
  exact mul_mul_mul_comm (phase K ^ m) (phase K ^ n) (normPow K s) (normPow K t)

theorem arch_zero (s : ℂ) : arch K 0 s = normPow K s := by simp [arch]

theorem arch_neg (m : ℤ) (s : ℂ) : arch K (-m) (-s) = (arch K m s)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← arch_add]; simp [arch_zero])

variable {K}

theorem coe_phase (x : Kˣ) : (phase K x : ℂ) = archEmb K x / ‖(x : K)‖ := rfl

theorem coe_arch (m : ℤ) (s : ℂ) (x : Kˣ) :
    (arch K m s x : ℂ) = (archEmb K x / ‖(x : K)‖) ^ m *
      Complex.exp (s * Real.log (modulus K x)) := by
  rw [arch, ContinuousMonoidHom.mul_apply, ContinuousMonoidHom.zpow_apply,
    Units.val_mul, Units.val_zpow_eq_zpow_val, coe_phase, coe_normPow]

@[simp] theorem exponent_arch (m : ℤ) (s : ℂ) : (arch K m s).exponent = s.re :=
  exponent_eq fun x ↦ by
    rw [coe_arch, norm_mul, norm_zpow, norm_div, norm_archEmb, Complex.norm_of_nonneg
      (norm_nonneg _), div_self (norm_ne_zero_iff.mpr x.ne_zero), one_zpow, one_mul,
      ← coe_normPow, norm_normPow]

theorem arch_neg_one (m : ℤ) (s : ℂ) :
    (arch K m s (-1) : ℂ) = (-1 : ℂ) ^ m := by simp [coe_arch, coe_modulus]

end OAI.NumberTheory.Langlands.LocalChar
