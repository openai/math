module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.RowHeat
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.OrbitSpeed
public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.FirstVariation
import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.ColumnEnergies
import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.ColumnEnergiesProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.HeatingClaim.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.HeatingClaim :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.heatingBound_holds
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.Season.holds)
