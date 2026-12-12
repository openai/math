module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.Surface
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.PartialRotation
import OAI.NumberTheory.Transcendence.PeriodBounds.Arena.CalculusProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.StepMotion.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.StepMotion :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.StepMotion.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.CodeFacts.holds)
