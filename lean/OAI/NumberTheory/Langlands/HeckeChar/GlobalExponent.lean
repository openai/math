module

public import OAI.NumberTheory.Langlands.GlobalDefs
public import OAI.Analysis.Langlands.CpowHom
public import OAI.NumberTheory.Langlands.AdeleSplit

/-!
# Norm twists of Hecke characters
-/

@[expose] public section
noncomputable section

open scoped NNReal

namespace OAI.NumberTheory.Langlands.HeckeChar

open Analysis.Langlands

variable (F : Type) [Field F] [NumberField F]

/-- The character x ↦ |x|^s. -/
def normPow (s : ℂ) : HeckeChar F :=
  (cpowHom s).comp (IdeleClass.modulus F)

@[simp] theorem normPow_zero : normPow F 0 = 1 := by
  rw [normPow, cpowHom_zero]; rfl

theorem normPow_add (s t : ℂ) : normPow F (s + t) = normPow F s * normPow F t := by
  rw [normPow, cpowHom_add]; rfl

@[simp] theorem normPow_neg (s : ℂ) : normPow F (-s) = (normPow F s)⁻¹ := by
  rw [normPow, cpowHom_neg]; rfl

variable {F}

theorem coe_normPow (s : ℂ) (x : IdeleClass F) :
    (normPow F s x : ℂ) = Complex.exp (s * Real.log (IdeleClass.modulus F x)) := rfl

theorem norm_normPow (s : ℂ) (x : IdeleClass F) :
    ‖(normPow F s x : ℂ)‖ = (IdeleClass.modulus F x : ℝ) ^ s.re :=
  norm_cpowHom _ _

/-- A pure norm power. -/
def IsNormPow (χ : HeckeChar F) : Prop :=
  ∃ s, χ = normPow F s

@[simp] theorem isNormPow_normPow (s : ℂ) : (normPow F s).IsNormPow := ⟨s, rfl⟩

variable (χ η : HeckeChar F)

/-- Complex exponent on the archimedean splitting. -/
@[no_expose] def param : ℂ :=
  (cpowHom_surjective (χ.comp (IdeleClass.split F))).choose

def exponent : ℝ := χ.param.re

def unitaryPart : HeckeChar F := χ / normPow F χ.exponent

theorem cpowHom_param : cpowHom χ.param = χ.comp (IdeleClass.split F) :=
  (cpowHom_surjective _).choose_spec

theorem apply_split (x : ℝ≥0ˣ) : χ (IdeleClass.split F x) = cpowHom χ.param x := by
  rw [cpowHom_param]; rfl

theorem coe_apply_sectionTime (t : Multiplicative ℝ) :
    (χ (IdeleClass.sectionTime F t) : ℂ) = Complex.exp (-χ.param * t.toAdd) := by
  rw [IdeleClass.sectionTime_apply, apply_split, coe_cpowHom,
    coe_negLogEquiv_symm_apply, Real.log_exp, Complex.ofReal_neg, mul_neg, neg_mul]

@[simp] theorem param_one : param (F := F) 1 = 0 := by
  apply cpowHom_injective
  rw [cpowHom_param, cpowHom_zero]
  rfl

@[simp] theorem param_mul : (χ * η).param = χ.param + η.param := by
  apply cpowHom_injective
  rw [cpowHom_param, cpowHom_add, cpowHom_param, cpowHom_param]
  rfl

@[simp] theorem param_inv : χ⁻¹.param = -χ.param := by
  apply cpowHom_injective
  rw [cpowHom_param, cpowHom_neg, cpowHom_param]
  rfl

@[simp] theorem param_div : (χ / η).param = χ.param - η.param := by
  simp [div_eq_mul_inv, sub_eq_add_neg]

theorem re_param : χ.param.re = χ.exponent := rfl

@[simp] theorem exponent_one : exponent (F := F) 1 = 0 := by simp [exponent]
@[simp] theorem exponent_mul : (χ * η).exponent = χ.exponent + η.exponent := by simp [exponent]
@[simp] theorem exponent_inv : χ⁻¹.exponent = -χ.exponent := by simp [exponent]
@[simp] theorem exponent_div : (χ / η).exponent = χ.exponent - η.exponent := by simp [exponent]

end OAI.NumberTheory.Langlands.HeckeChar
