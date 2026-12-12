module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Action
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Complex
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.CoreBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Fold
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Grade
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Slice
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Tensor
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Tick
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.BandReadings
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.Identity
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.Surface
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.MotionBase
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.StateLemmas
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.ReynoldsEstimate
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.Independence
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.Seam
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.CoreBounds
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.CoreBandReadings
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.FoldCore
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.GradeComplex
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.GradePile
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.MotionIntegralShift
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.MotionComplex
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.MotionGL
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.MotionLength
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.MotionPile
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.SliceLimit
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.TensorMany
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.TensorTwo
import OAI.NumberTheory.Transcendence.PeriodBounds.Arena.CalculusProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.AmbientProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.BitInsertionProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.ClaimsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.CoreProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ComplexProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.CoreResults

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.PoolPass.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.PoolPass :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.PoolPass.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Arena.ReynoldsFact.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.WarmLaw.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.WarmLaw :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.WarmLaw.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.AmbientFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.HeatFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.WarmBoundLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Arena.ReynoldsFact.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.UniformLengthLaw.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.WarmFacts.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.WarmFacts :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.WarmFacts.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.HeatFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.WarmLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.WarmBoundLaw.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.CoreBoundFacts.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.CoreBoundFacts :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.CoreBoundFacts.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.CoreFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.AmbientFacts.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ExtLaw.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ExtLaw :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ExtLaw.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.CoreFacts.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.IdentityLaw.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.IdentityLaw :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.IdentityLaw.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.AmbientFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.CoreFacts.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ReindexLaw.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ReindexLaw :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ReindexLaw.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.AmbientFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.CoreFacts.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.SliceComparison.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.SliceComparison :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.SliceComparison.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.AmbientFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.CoreFacts.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.TensorLaw.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.TensorLaw :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.TensorLaw.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.AmbientFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.CoreFacts.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.PileLaw.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.PileLaw :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.PileLaw.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.AmbientFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.CoreFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ExtLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.TensorLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ReindexLaw.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.SliceRateLaw.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.SliceRateLaw :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.SliceRateLaw.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.AmbientFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.CoreFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.SliceComparison.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.TensorFacts.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.TensorFacts :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.TensorFacts.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ExtLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ReindexLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.TensorLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.PileLaw.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.FoldLaw.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.FoldLaw :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.FoldLaw.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.CoreFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.FoldBaseFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.TensorFacts.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.GradeLaw.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.GradeLaw :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.GradeLaw.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.GradeBaseFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.CoreFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.TensorFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.AmbientFacts.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.CGradeLaw.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.CGradeLaw :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.CGradeLaw.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.TensorFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.GradeLaw.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.GLBase.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.GLBase :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.GLBase.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Arena.ReynoldsFact.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.AmbientFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.CoreFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.CodeFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.PoolPass.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.IdentityLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.TensorFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.GradeLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.CoreBoundFacts.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.RateLaw.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.RateLaw :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.RateLaw.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Arena.ReynoldsFact.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.AmbientFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.CoreFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.CodeFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.PoolPass.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.IdentityLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.TensorFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.GradeLaw.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.RunLaw.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.RunLaw :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.RunLaw.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Arena.ReynoldsFact.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.AmbientFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.CoreFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.CodeFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.PoolPass.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.IdentityLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.TensorFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.GradeLaw.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ActBlockLaw.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ActBlockLaw :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ActBlockLaw.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.GLBase.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.TensorFacts.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.GradeFacts.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.GradeFacts :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.GradeFacts.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.GradeLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.CGradeLaw.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.TickFacts.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.TickFacts :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.TickFacts.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.BakerFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.AmbientFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.CoreLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.TensorFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.RunLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.GLBase.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ActLaw.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ActLaw :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ActLaw.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.CoreFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.AmbientFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.TickFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.GLBase.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.TensorFacts.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.LabelBlockLaw.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.LabelBlockLaw :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.LabelBlockLaw.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ActBlockLaw.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.LabelLaw.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.LabelLaw :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.LabelLaw.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ActLaw.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.WireBlockLaw.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.WireBlockLaw :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.WireBlockLaw.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ContragredientLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.LabelBlockLaw.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.WireLaw.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.WireLaw :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.WireLaw.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ContragredientLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.LabelLaw.holds)
