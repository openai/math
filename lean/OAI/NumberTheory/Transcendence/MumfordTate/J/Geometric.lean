module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.Components
public import OAI.NumberTheory.Transcendence.MumfordTate.J.TameSpecAlgo
public import OAI.NumberTheory.Transcendence.MumfordTate.E.OracleDefs

/-! # Interface: from period data to inputs for adelic calculations -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J

open Matrix Effective

/-- In stable coordinates, compute the image modulo each positive integer.
Also compute a threshold outside which all representations at other
coefficient primes are unramified. -/
def galoisData : SysData :=
  fun K _ n _ _ _ X =>
    ALL (ρ : GK K →* GL n ZHat) (_ : ∀ p g, X.rho p g = realize ρ p g),
      E.rhoData ρ ∧ₑ FIND b : ℕ, ∀ p : Nat.Primes, b < p.val → UnramifiedAt ρ p

/-- Effective inputs expected from the geometry of the systems. -/
structure GeometricInput (geo : GeoPred) : Prop where
  components : SysReduction (sysPeriodData geo) componentsData
  galois : SysReduction (sysPeriodData geo) galoisData
  adapted : AdaptedAlgorithm geo
  jet : JetAlgorithm geo

end OAI.NumberTheory.Transcendence.MumfordTate.J
