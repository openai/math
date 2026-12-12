module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.DefectExtra
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.Surface
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.FiniteRotation
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.DefectLimit
import OAI.NumberTheory.Transcendence.PeriodBounds.Arena.CalculusProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.AmbientProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.CoreProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.SurfaceResults
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.CoreResults
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ComplexResults
import OAI.NumberTheory.Transcendence.PeriodBounds.DigitBand.CropProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.DefectExtra.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.DefectExtra :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.DefectExtra.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.AmbientFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.CoreFacts.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Rotation.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Rotation :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Rotation.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.DigitBand.CropFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.HeatFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.AmbientFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.CodeFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.PoolPass.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.StepMotion.holds)
