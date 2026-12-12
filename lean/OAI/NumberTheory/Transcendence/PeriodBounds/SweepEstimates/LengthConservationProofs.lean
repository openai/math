module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeGrids.Compatibility
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeGrids.Tests
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeGrids.Transverse
public import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.LengthConservation
public import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.GridEstimates
public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.ShearCancellation
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.Interpolation.HermitianBounds
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.OrientationComparisonProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.ClampedSpeedsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.ColumnEnergiesProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.Compass.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.Compass :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.lengthComparison_holds
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.Kinetic.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.BandStepComparison.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Scalars.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Vec.FirstVariation.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Average.holds.{0})
