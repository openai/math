module

public import OAI.NumberTheory.Langlands.HeckeDefs
public import OAI.NumberTheory.Langlands.AdeleBasic

/-!
# Hecke characters
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

/-- Continuous (quasi-)character of the idele class group of a number field. -/
abbrev HeckeChar (F : Type) [Field F] [NumberField F] := IdeleClass F →ₜ* ℂˣ

variable {F : Type} [Field F] [NumberField F]

namespace HeckeChar

variable (χ η : HeckeChar F) (v : Place F)

def onIdele : Idele F →ₜ* ℂˣ :=
  χ.comp (IdeleClass.mk F)

def localComponent : LocalChar v.Comp :=
  χ.comp (IdeleClass.single v)

theorem onIdele_apply (x : Idele F) : χ.onIdele x = χ (IdeleClass.mk F x) := rfl

theorem localComponent_apply (x : v.Compˣ) :
    χ.localComponent v x = χ (IdeleClass.single v x) := rfl

@[simp] theorem onIdele_principal (x : Fˣ) :
    χ.onIdele (Idele.principal F x) = 1 := by simp [onIdele_apply]

@[simp] theorem onIdele_single (x : v.Compˣ) :
    χ.onIdele (Idele.single v x) = χ.localComponent v x := rfl

theorem onIdele_injective : Function.Injective (onIdele (F := F)) := by
  intro χ η h
  ext x
  induction x using IdeleClass.induction_on with
  | _ x => rw [← onIdele_apply, ← onIdele_apply, h]

@[simp] theorem onIdele_one : onIdele (F := F) 1 = 1 := rfl
@[simp] theorem onIdele_mul : (χ * η).onIdele = χ.onIdele * η.onIdele := rfl
@[simp] theorem onIdele_inv : χ⁻¹.onIdele = χ.onIdele⁻¹ := rfl
@[simp] theorem onIdele_div : (χ / η).onIdele = χ.onIdele / η.onIdele := rfl

@[simp] theorem localComponent_one : localComponent 1 v = 1 := rfl

@[simp] theorem localComponent_mul :
    (χ * η).localComponent v = χ.localComponent v * η.localComponent v := rfl

@[simp] theorem localComponent_inv : χ⁻¹.localComponent v = (χ.localComponent v)⁻¹ := rfl

@[simp] theorem localComponent_div :
    (χ / η).localComponent v = χ.localComponent v / η.localComponent v := rfl

@[simp] theorem localComponent_pow (n : ℕ) :
    (χ ^ n).localComponent v = χ.localComponent v ^ n := by
  induction n with
  | zero => simp
  | succ _ h => simp only [pow_succ, localComponent_mul, h]

@[simp] theorem localComponent_zpow (n : ℤ) :
    (χ ^ n).localComponent v = χ.localComponent v ^ n := by
  cases n with
  | ofNat => exact localComponent_pow ..
  | negSucc => simp

end HeckeChar

end OAI.NumberTheory.Langlands

open OAI.NumberTheory.Langlands in
theorem OAI.NumberTheory.Langlands.ContinuousMonoidHom.IsUnitary.localComponent
    {F : Type} [Field F] [NumberField F] {χ : HeckeChar F}
    (h : χ.IsUnitary) (v : Place F) : (χ.localComponent v).IsUnitary :=
  fun _ ↦ h _
