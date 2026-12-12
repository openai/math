module

public import Mathlib

import OAI.NumberTheory.Transcendence.Schanuel.Proof

public section

namespace OAI.NumberTheory.Transcendence

/-- The full Schanuel bound over ℚ, including the empty tuple. -/
theorem schanuel (n : ℕ) (z : Fin n → ℂ) (hz : LinearIndependent ℚ z) :
    (n : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      (Set.range z ∪ Set.range (Complex.exp ∘ z))) :=
  Schanuel.Conjecture.holds n z hz

end OAI.NumberTheory.Transcendence
