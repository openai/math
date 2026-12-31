module

public import OAI.NumberTheory.Langlands.HeckeChar.GlobalUnitary
public import OAI.NumberTheory.Langlands.AdeleMeasurableSpace
import OAI.NumberTheory.Langlands.ContinuousMonoidHom.ContinuousMonoidHomApply

/-!
# Global Tate integral
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeChar

open Analysis.Langlands

open _root_.MeasureTheory

variable {F : Type} [Field F] [NumberField F]
variable (χ : HeckeChar F)

/-- Twist at x (as complex value). -/
@[expose] def twistVal (s : ℂ) (x : IdeleClass F) : ℂ :=
  (χ * normPow F s) x

theorem twistVal_mk (s : ℂ) (x : Idele F) :
    χ.twistVal s (IdeleClass.mk F x) = (χ * normPow F s).onIdele x := rfl

theorem twistVal_eq (s : ℂ) (x : IdeleClass F) :
    χ.twistVal s x = χ x * Complex.exp (s * Real.log (IdeleClass.modulus F x)) := rfl

theorem twistVal_time (s : ℂ) (x : IdeleClass F) :
    χ.twistVal s x = χ x * Complex.exp (-s * (IdeleClass.time F x).toAdd) := by
  rw [twistVal_eq, IdeleClass.time_apply, negLogEquiv_apply]
  simp

@[fun_prop] theorem continuous_twistVal (s : ℂ) : Continuous (χ.twistVal s) :=
  Units.continuous_val.comp (map_continuous _)

theorem norm_twistVal (s : ℂ) (x : IdeleClass F) :
    ‖χ.twistVal s x‖ = Real.exp (-(s.re + χ.exponent) * (IdeleClass.time F x).toAdd) := by
  rw [twistVal, norm_apply, exponent_mul, exponent_normPow, IdeleClass.time_apply, negLogEquiv_apply,
    toAdd_ofAdd, Real.rpow_def_of_pos (Units.coe_nnreal_pos _)]
  ring_nf

theorem twistVal_mul (s : ℂ) (x y : IdeleClass F) :
    χ.twistVal s (x*y) = χ.twistVal s x * χ.twistVal s y := by
  rw [twistVal, map_mul]; rfl

theorem twistVal_inv (s : ℂ) (x : IdeleClass F) :
    χ⁻¹.twistVal (1-s) x⁻¹ = χ.twistVal (s-1) x := by
  rw [twistVal, show 1 - s = -(s - 1) by ring, normPow_neg, ← mul_inv, map_inv,
    ContinuousMonoidHom.inv_apply, inv_inv, twistVal]

theorem twistVal_sub_one (s : ℂ) (x : IdeleClass F) :
    χ.twistVal (s-1) x = ((IdeleClass.modulus F x : ℝ) : ℂ)⁻¹ * χ.twistVal s x := by
  rw [twistVal_eq, twistVal_eq, sub_mul, Complex.exp_sub, one_mul, ← Complex.ofReal_exp,
    Real.exp_log (Units.coe_nnreal_pos _)]
  ring

@[expose] def integrand (f : Adele F → ℂ) (s : ℂ) (x : Idele F) : ℂ :=
  f x * χ.twistVal s (IdeleClass.mk F x)

@[fun_prop] theorem continuous_integrand {f : Adele F → ℂ} (hf : Continuous f) (s : ℂ) :
    Continuous (χ.integrand f s) := by unfold integrand; fun_prop

@[expose] def zeta (μ : Measure (Idele F)) (f : Adele F → ℂ) (s : ℂ) : ℂ :=
  ∫ x, χ.integrand f s x ∂μ

structure GoodTest (μ : Measure (Idele F)) (f : Adele F → ℂ) : Prop where
  continuous : Continuous f
  integrable (χ : HeckeChar F) {s : ℂ} (hs : 1 < s.re + χ.exponent) :
    Integrable (χ.integrand f s) μ

end OAI.NumberTheory.Langlands.HeckeChar
