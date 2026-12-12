module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Marking.Functoriality

/-!
Statement for arithmetic calibrations. Cf. also `Resonance`.
-/

namespace OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies

/-- Marked comparison assertions, also discharging the Artin dependency
(e.g. in `Eta.Sound.walk`). -/
@[expose] public def ArithmeticComparisonLaws : Prop :=
  BettiMarkingLaws ∧ ArtinKit

end OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies
