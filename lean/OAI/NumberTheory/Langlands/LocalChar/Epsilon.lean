module

public import OAI.NumberTheory.Langlands.LocalChar.LocalL
public import OAI.NumberTheory.Langlands.LocalChar.Gamma

/-!
# Local epsilon factor
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LocalChar

variable {K : Type} [NontriviallyNormedField K] [LocalFld K]
variable (χ : LocalChar K) (ψ : AddCharacter K)

/-- Epsilon factor as meromorphic function. Intended with nontrivial ψ. -/
def epsilon : MerUnits :=
  χ.gamma ψ * χ.L / (χ⁻¹.L.reflect 1)

theorem gamma_eq : χ.gamma ψ = χ.epsilon ψ * (χ⁻¹.L.reflect 1) / χ.L := by
  rw [epsilon, div_mul_cancel, mul_div_cancel_right]

open Classical in
/-- Epsilon factor at the center. -/
@[no_expose] def rootNumber : ℂˣ :=
  if h : χ.epsilon ψ (1/2) ≠ 0 then Units.mk0 _ h else 1

theorem coe_rootNumber_of_ne_zero (h : χ.epsilon ψ (1/2) ≠ 0) :
    (χ.rootNumber ψ : ℂ) = χ.epsilon ψ (1/2) := by rw [rootNumber, dite_eq_left h]; rfl

end OAI.NumberTheory.Langlands.LocalChar
