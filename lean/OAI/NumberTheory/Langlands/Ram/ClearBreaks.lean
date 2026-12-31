module

public import OAI.NumberTheory.Langlands.Ram.Herbrand

@[expose] public section

namespace OAI.NumberTheory.Langlands.Ram

/-- Ability to clear any rational break denominator through extension. -/
def ClearBreaks : Prop :=
  ∀ (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
     (r : ℚ), 0 ≤ r →
    ∃ (L : Type) (_ : NontriviallyNormedField L) (_ : LocalFld L) (_ : IsUltrametricDist L)
      (f : K →+* L), Continuous f ∧ ∃ n : ℕ, psi K L (r : ℝ) = n
