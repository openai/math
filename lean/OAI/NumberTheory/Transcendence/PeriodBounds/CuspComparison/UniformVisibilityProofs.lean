module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.ClassicalBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.VisibilityBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.PlaneOptima
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspLimits.Minimization
import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.CostEstimates
import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.UniformVisibility
import OAI.NumberTheory.Transcendence.PeriodBounds.Arena.CalculusProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ElementaryShearProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.SurfaceResults
import OAI.NumberTheory.Transcendence.PeriodBounds.LawsProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Broadcast.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Broadcast :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Broadcast.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateLaws.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.MeasurableDiskLaws.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.Edge.holds.{(0+1)})

theorem OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Glow.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Glow :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Glow.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateLaws.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.StepMotion.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ShearOne.holds)
