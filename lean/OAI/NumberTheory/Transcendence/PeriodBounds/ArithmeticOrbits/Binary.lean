module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Alphabet

/-!
# Local digit convention

Convenience duplicate of MetricCompletion baseTwo, to spare imports.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits

abbrev binary : Digit := ⟨2, Nat.prime_two⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits
