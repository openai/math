module

public import OAI.NumberTheory.Langlands.PNT.Primes
import OAI.NumberTheory.Langlands.PNT.ChebStep.OnLine
import OAI.NumberTheory.Langlands.PNT.OnLine
import OAI.NumberTheory.Langlands.PNT.ClosureEuler

/-!
# SharpPrime closure
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.PNT

attribute [local instance] eulerPNT

theorem sharpPrimeTheorem : SharpPrimeTheorem := by
  exact sharpInput.prime

end OAI.NumberTheory.Langlands.PNT
