module

public import OAI.NumberTheory.Langlands.AddCharacter
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.RingTheory.Trace.Defs

/-!
# Standard local additive character: definition by its characterization
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {K : Type} [NontriviallyNormedField K]

/-- Formula characterizing the standard character (`K` a local field as in
`LocalFld`). The archimedean sign is positive. -/
structure IsStdCharacter (ψ : AddCharacter K) : Prop where
  arch [Algebra ℝ K] [NormSMulClass ℝ K] (x : K) :
    ψ x = Real.fourierChar (Algebra.trace ℝ K x)
  padic (p : ℕ) [Fact p.Prime] [Algebra ℚ_[p] K] [NormSMulClass ℚ_[p] K]
      (x : K) (n : ℕ) (z : ℤ)
      (hz : ‖Algebra.trace ℚ_[p] K x - z / (p : ℚ_[p]) ^ n‖ ≤ 1) :
    ψ x = Real.fourierChar (-(z / (p : ℝ) ^ n))

/-- Standard additive character. Intended for `[LocalFld K]`. -/
def stdCharacter (K : Type) [NontriviallyNormedField K] : AddCharacter K :=
  Classical.epsilon IsStdCharacter

theorem isStdCharacter_stdCharacter_of_exists (h : ∃ ψ : AddCharacter K, IsStdCharacter ψ) :
    IsStdCharacter (stdCharacter K) :=
  Classical.epsilon_spec h

end OAI.NumberTheory.Langlands
end
