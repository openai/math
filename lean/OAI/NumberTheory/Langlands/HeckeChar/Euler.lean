module

public import OAI.NumberTheory.Langlands.GlobalDefs
public import OAI.NumberTheory.Langlands.LocalChar.Conductor
public import OAI.NumberTheory.Langlands.LocalChar.Finite
public import OAI.NumberTheory.Langlands.LocalChar.Arch
public import OAI.NumberTheory.Langlands.LFuncBasic
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs

/-!
# Euler data of Hecke characters

See `HeckeCharacterProduct` for almost-everywhere unramifiedness.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeChar

open Langlands

open _root_.NumberField

variable {F : Type} [Field F] [NumberField F]
variable (χ : HeckeChar F)

/-- Norm of the finite conductor. -/
def conductorNorm : ℕ :=
  ∏ᶠ v : FinPlace F, v.q ^ (χ.localComponent v.toPlace).conductor

theorem conductorNorm_pos : 0 < χ.conductorNorm := by
  change 1 ≤ χ.conductorNorm
  unfold conductorNorm
  exact one_le_finprod (fun v ↦ pow_pos v.q_pos _)

/-- Euler data; conductor includes the absolute discriminant. -/
def euler : EulerData F where
  roots v := (χ.localComponent v.toPlace).roots
  arch v := (χ.localComponent v.toPlace).shifts
  conductor := |(discr F : ℝ)| * χ.conductorNorm
  conductor_pos := mul_pos (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero F)))
    (Nat.cast_pos.mpr χ.conductorNorm_pos)

theorem euler_roots (v : FinPlace F) :
    χ.euler.roots v = (χ.localComponent v.toPlace).roots := rfl

theorem euler_arch (v : InfinitePlace F) :
    χ.euler.arch v = (χ.localComponent v.toPlace).shifts := rfl

theorem euler_conductor : χ.euler.conductor = |(discr F : ℝ)| * χ.conductorNorm := rfl

theorem one_le_euler_conductor : 1 ≤ χ.euler.conductor := by
  rw [euler_conductor]
  apply one_le_mul_of_one_le_of_one_le
  · exact_mod_cast (Int.add_one_le_of_lt (abs_pos.mpr (discr_ne_zero F)))
  · exact_mod_cast χ.conductorNorm_pos

@[simp] theorem conductorNorm_one : conductorNorm (F := F) 1 = 1 := by
  simp [conductorNorm]

@[simp] theorem conductorNorm_inv : χ⁻¹.conductorNorm = χ.conductorNorm := by
  simp [conductorNorm]

theorem euler_conductor_inv : χ⁻¹.euler.conductor = χ.euler.conductor := by
  simp [euler_conductor]

theorem euler_inv_of_isUnitary (hχ : χ.IsUnitary) : χ⁻¹.euler = χ.euler.bar := by
  apply EulerData.ext
  · funext v
    rw [euler_roots, localComponent_inv]
    exact LocalChar.roots_inv_of_isUnitary (hχ.localComponent _)
  · funext v
    rw [euler_arch, localComponent_inv]
    exact LocalChar.shifts_inv_of_isUnitary _ (hχ.localComponent _)
  · exact χ.euler_conductor_inv

end OAI.NumberTheory.Langlands.HeckeChar
