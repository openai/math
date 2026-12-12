module

public import OAI.NumberTheory.Transcendence.Modularity.GalEC.Trace
public import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction

/-!
# Compatibility of L-coefficients and traces at good primes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.EC

open Filter

def EulerGoodTheory : Prop :=
  ∀ E : EC ℚ, ∀ᶠ q : Nat.Primes in cofinite,
    (∃ M : EC ℤ_[q], M.Gives E) ∧ E.toWeierstrassCurve.LFunction q = E.a q

end OAI.NumberTheory.Transcendence.Modularity.EC
