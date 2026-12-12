module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Box
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Ideal
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.LimitStatistics
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.PairedLowerBound
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.ReferenceChartsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.CenteredTemplatesProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.BandProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Ideals.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Ideals :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Ideals.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.RetainedCoordinates.Heats.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.NegligiblePermutation.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.CyclicCoordinates.Claims.holds)
