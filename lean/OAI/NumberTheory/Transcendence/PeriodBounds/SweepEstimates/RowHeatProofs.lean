module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.ClampOrder
public import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.RowHeat
public import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.HomogeneousHeat
public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.Reflections
public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.SpectatorCosts
public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.MeasurementBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.SpeedTests
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.LocalDensity
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.CircuitCosts
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.Reading
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.TriangleTest
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.AmbientLimits
import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.ClampedSpeeds
import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.ClampedSpeedsProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.CurtainClaim.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.CurtainClaim :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.clampedSpeeds_holds
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.Kinetic.holds)
