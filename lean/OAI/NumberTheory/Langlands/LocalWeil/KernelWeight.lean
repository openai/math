module

public import OAI.NumberTheory.Langlands.LocalWeil.KernelHaar
public import OAI.ArithmeticGeometry.Langlands.ArchKernel.Sheets
public import OAI.NumberTheory.Langlands.LocalKernel

/-!
# Sheet formulas for the classical kernel density
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace LocalWeil

open _root_.MeasureTheory Set TimeGroup ArithmeticGeometry.Langlands.ArchKernel Function
open scoped ENNReal

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]

lemma arch_localWeight (a : Kˣ) :
    (localWeight K a : ℝ) =
      Real.exp (-(localTime K a).toAdd / 2) / ‖1 - (a : K)‖ ^ absDegree K := by
  have he (x : ℝ) : Real.sqrt (Real.exp x) = Real.exp (x/2) := by
    have : Real.exp x = Real.exp (x/2)^2 := by rw [pow_two, ← Real.exp_add,add_halves]
    rw [this,Real.sqrt_sq (Real.exp_pos _).le]
  rw [localWeight,localStep_arch,one_mul,NNReal.coe_div,coe_modulus (x := 1 - (a : K)),
    Real.coe_sqrt,← exp_neg_localTime,he]

lemma weight_complex (h : absDegree K = 2) (z : TimeGroup Circle) :
    (localWeight K (classArith K (sheet K z)) : ℝ) = plusDensity z.1.toAdd z.2 := by
  rw [arch_localWeight,h,localTime_classArith_arch,ntime_sheet, ← norm_archEmb,map_sub,map_one,
    classArith_sheet_complex h,polar_coe,← plusDensity_inv,plusDensity]
  rw [Circle.coe_inv,mul_inv, ← Complex.ofReal_inv, ← Real.exp_neg, ← neg_div]

private lemma radial (x : ℝ) :
    Real.exp (-x / 2) / |1 - Real.exp (-x)| = plusRadial x := by
  rcases le_total 0 x with hx|hx
  · rw [plusRadial,abs_of_nonneg hx,abs_of_nonneg (sub_nonneg.mpr
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)))]
  have ha := abs_of_nonpos (sub_nonpos.mpr (Real.one_le_exp (neg_nonneg.mpr hx)))
  have e : 1 - Real.exp x = Real.exp x * -(1 - Real.exp (-x)) := by
    rw [mul_neg,mul_sub, mul_one, ← Real.exp_add]
    simp
  rw [ha,plusRadial,abs_of_nonpos hx,neg_neg,e,← div_div,
    ← Real.exp_sub, show x / 2 - x = -x / 2 by ring]

lemma weight_realPos (h : absDegree K = 1) (x : ℝ) :
    (localWeight K (realPos K x) : ℝ) = plusRadial x := by
  rw [arch_localWeight,realPos,localTime_localScale, localScale_val,h,pow_one,
    ← (realHom K).map_one, ← map_sub,
    (isometry_realHom K).norm_map_of_map_zero (map_zero _),Real.norm_eq_abs]
  simpa using radial x

lemma weight_realNeg (h : absDegree K = 1) (x : ℝ) :
    (localWeight K (realNeg K x) : ℝ) = minusDensity x := by
  rw [arch_localWeight,realNeg,localTime_neg_unit,realPos,localTime_localScale,Units.val_neg,
    localScale_val,h,pow_one,sub_neg_eq_add,← (realHom K).map_one, ← map_add,
    (isometry_realHom K).norm_map_of_map_zero (map_zero _),Real.norm_eq_abs,
    abs_of_pos (by positivity)]
  simp [minusDensity]

end OAI.NumberTheory.Langlands.LocalWeil
