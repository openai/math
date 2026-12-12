module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.UniformSeeds
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.SeedProjection
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspLimits.ActivationFamilies
import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.CostEstimates
import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.UniformVisibilityProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.ClassicalBoundsProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Beacons.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Beacons :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Beacons.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Broadcast.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.EntropyReadingBounds.holds)
