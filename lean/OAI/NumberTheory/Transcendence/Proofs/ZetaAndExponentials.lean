module

public import OAI.NumberTheory.Transcendence.Curves.Integrals.Frame
public import OAI.NumberTheory.Transcendence.Drive.Operations
import OAI.NumberTheory.Transcendence.Drive.Closure
import OAI.NumberTheory.Transcendence.Drive.Path
import OAI.NumberTheory.Transcendence.Proofs.CurvePeriodFoundations

/-! # Zeta And Exponentials -/

public section

theorem OAI.NumberTheory.Transcendence.Drive.Closure.assembled :
    OAI.NumberTheory.Transcendence.Drive.Closure :=
  @OAI.NumberTheory.Transcendence.Drive.assemblyStepClosure

theorem OAI.NumberTheory.Transcendence.Curves.CoverReadyQual.assembled :
    OAI.NumberTheory.Transcendence.Curves.CoverReadyQual :=
  @OAI.NumberTheory.Transcendence.Drive.Path.assemblyStepReadyQual
    (@OAI.NumberTheory.Transcendence.Curves.ProGalois.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Perfect.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.CurveTopo.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheets.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Cover.WindowKit.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Cover.HasTransferQual.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Continuation.ContinuationClaim.assembled)
