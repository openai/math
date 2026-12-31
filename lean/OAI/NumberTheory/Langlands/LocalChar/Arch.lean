module

public import OAI.NumberTheory.Langlands.LocalChar.ArchClass

/-!
# Gamma shifts for archimedean characters
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LocalChar

open Langlands

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
variable (χ : LocalChar K)

/-- Shift in Γ_ℝ (real place) or Γ_ℂ (complex place). -/
def shift : ℂ := χ.param + χ.weight.natAbs / (absDegree K : ℂ)

/-- Gamma shifts, all based on Γ_ℝ. -/
def shifts : Multiset ℂ :=
  if absDegree K = 1 then {χ.shift} else {χ.shift, χ.shift + 1}

theorem card_shifts : χ.shifts.card = absDegree K := by
  rcases absDegree_arch K with d|d <;> simp [shifts, d]

theorem re_shift_eq :
    χ.shift.re = χ.exponent + χ.weight.natAbs / (absDegree K : ℝ) := by simp [shift]

theorem exponent_le_re_shift : χ.exponent ≤ χ.shift.re := by
  rw [re_shift_eq]; exact le_add_of_nonneg_right (by positivity)

theorem exponent_le_re_of_mem_shifts {z : ℂ} (hz : z ∈ χ.shifts) :
    χ.exponent ≤ z.re := by
  rcases show z = χ.shift ∨ z = χ.shift + 1 from by
    unfold shifts at hz
    split at hz <;> simp at hz <;> tauto with rfl|rfl
  · exact χ.exponent_le_re_shift
  · rw [Complex.add_re, Complex.one_re]
    exact χ.exponent_le_re_shift.trans (le_add_of_nonneg_right zero_le_one)

theorem shift_mul_normPow (s : ℂ) : (χ * normPow K s).shift = χ.shift + s := by
  simp [shift, add_right_comm]

theorem shifts_mul_normPow (s : ℂ) :
    (χ * normPow K s).shifts = χ.shifts.map (· + s) := by
  unfold shifts
  rw [shift_mul_normPow]
  split <;> simp [add_right_comm]

open scoped ComplexConjugate

theorem shift_inv_of_isUnitary (h : χ.IsUnitary) : χ⁻¹.shift = conj χ.shift := by
  have hp : conj χ.param = -χ.param := by
    apply Complex.ext <;> simp [(χ.isUnitary_iff).mp h]
  simp [shift, hp]

theorem shifts_inv_of_isUnitary (h : χ.IsUnitary) :
    χ⁻¹.shifts = χ.shifts.map conj := by
  unfold shifts
  rw [shift_inv_of_isUnitary _ h]
  split <;> simp

end OAI.NumberTheory.Langlands.LocalChar
