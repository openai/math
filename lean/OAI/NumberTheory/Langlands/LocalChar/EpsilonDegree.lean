module

public import OAI.NumberTheory.Langlands.LocalTateAPI
public import OAI.NumberTheory.Langlands.MerUnits.Exponent

/-!
# Degree of local epsilon
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LocalChar

open MerUnits

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [LocalTateAt K]
variable (χ : LocalChar K) {ψ : AddCharacter K}

theorem epsilon_hasExponent_arch [IsArch K] :
    (χ.epsilon (stdCharacter K)).HasExponent 0 := by
  rw [LocalTateAt.epsilon_arch]
  exact hasExponent_const _

variable [IsUltrametricDist K]

theorem epsilon_hasDegree (hψ : ψ ≠ 1) :
    (χ.epsilon ψ).HasDegree (resCard K) (χ.conductor + ψ.conductor) := by
  let r : ℝ := Real.log (resCard K) * (χ.conductor + (ψ.conductor : ℝ))
  have e : -((χ.conductor : ℂ) + ψ.conductor) * Real.log (resCard K) = -(r : ℂ) := by
    simp [r]; ring
  rw [LocalTateAt.epsilon_finite χ hψ, e]
  have := (hasExponent_const (χ.rootNumber ψ)).mul
    ((hasExponent_expLinear r).translate (-(1/2)))
  rw [zero_add] at this
  unfold HasDegree; push_cast; exact this

theorem Unramified.epsilon_eq_one {χ : LocalChar K} (hχ : χ.Unramified)
    (hψ : ψ ≠ 1) (hb : ψ.conductor = 0) :
    χ.epsilon ψ = 1 := by
  rw [LocalTateAt.epsilon_finite χ hψ, LocalTateAt.rootNumber_unramified hχ hψ, hb,
    χ.conductor_eq_zero.mpr hχ]
  simp

end OAI.NumberTheory.Langlands.LocalChar
