module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.ThermalBatch
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.SeedProjection
public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.OrbitMeasurements

/-!
# Admissible grid interface

Compare LocalEstimates.Exec.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation

variable [Digit] [Arena.Facts] [OriginalSpaceLaws]

/-- Grid criteria. -/
def AdmitsGridAssignment {Ω : Type} (Z : ThermalSequence Ω) (N : ℕ) {t : Therm} (W : Square Z.B t) : Prop :=
  (∃ a : Activation Z.B, a.ActivatedSeed Z.K ∧ a.Mark W) ∧
  ∃ σ, Grid.Core Vec.gauge Z.K N σ W

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation
