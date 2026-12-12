module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Defect
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Fee
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.PrefixProjection
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Maxwell
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Speed
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.StateLemmas
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.DefectLimit
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.DefectMotion
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.DefectOps
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.PrefixProjectionParticipation
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.PrefixProjectionFee
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.PrefixProjectionState
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.MixBridge
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.MixClosure
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.MixComplex
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.MixReal
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.SpeedOrbit
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.SpeedZoom
import OAI.NumberTheory.Transcendence.PeriodBounds.Arena.CalculusProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.AmbientProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.BitInsertionProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.CoreProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.SurfaceProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.TailProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ComplexResults
import OAI.NumberTheory.Transcendence.PeriodBounds.DigitBand.CropProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.DigitBand.FiniteTailProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.DefectLaw.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.DefectLaw :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.DefectLaw.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.AmbientFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.CoreFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.CoreBoundFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ComparatorRateLaw.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.MaxwellActLaw.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.MaxwellActLaw :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.MaxwellActLaw.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.TensorFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ComplexFacts.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.MaxwellBridgeLaw.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.MaxwellBridgeLaw :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.MaxwellBridgeLaw.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.TensorFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ActionFacts.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.MaxwellLaw.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.MaxwellLaw :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.MaxwellLaw.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.TensorFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ActionFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.DialFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.RebaseLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ComparatorLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.SliceLaw.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.MaxwellTensorLaw.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.MaxwellTensorLaw :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.MaxwellTensorLaw.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.TensorFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ComplexFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.GradeFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.FlagFacts.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.RMaxwellActLaw.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.RMaxwellActLaw :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.RMaxwellActLaw.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.TensorFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ActionFacts.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.RMaxwellLaw.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.RMaxwellLaw :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.RMaxwellLaw.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.TensorFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ActionFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.DialFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.RebaseLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ComparatorLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.SliceLaw.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.RMaxwellTensorLaw.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.RMaxwellTensorLaw :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.RMaxwellTensorLaw.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.TensorFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ActionFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.GradeFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.FlagFacts.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.DefectCutLaw.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.DefectCutLaw :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.DefectCutLaw.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.DefectLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.CoreLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.DefectExtra.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.SliceLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.RebaseLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ComparatorLaw.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.DefectOpLaw.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.DefectOpLaw :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.DefectOpLaw.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.DefectLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.TensorFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.CoreFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.GradeBaseFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.GradeFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.DefectExtra.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.DefectPileLaw.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.DefectPileLaw :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.DefectPileLaw.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.DefectLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.PileLaw.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.MaxwellFacts.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.MaxwellFacts :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.MaxwellFacts.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.RMaxwellLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.RMaxwellTensorLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.RMaxwellActLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.MaxwellLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.MaxwellTensorLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.MaxwellActLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.MaxwellBridgeLaw.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.PrefixBoundLaw.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.PrefixBoundLaw :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.PrefixBoundLaw.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Arena.ReynoldsFact.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.AmbientFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.CoreFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.TensorFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.WarmFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ActionFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.FoldBaseFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.FoldFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Rotation.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.PrefixProjectionLaw.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.PrefixProjectionLaw :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.PrefixProjectionLaw.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Arena.ReynoldsFact.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.AmbientFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.CoreFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.TensorFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.WarmFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ActionFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.FoldBaseFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.FoldFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Rotation.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.DefectActionLaw.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.DefectActionLaw :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.DefectActionLaw.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.DefectLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ActionFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.DefectOpLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.AmbientFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.CoreFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.TensorFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.CodeFacts.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.FeeLaw.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.FeeLaw :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.FeeLaw.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Arena.ReynoldsFact.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.AmbientFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.CoreFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.TensorFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.WarmFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ActionFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.FoldBaseFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.FoldFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Rotation.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.PoolPass.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.DefectFacts.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.DefectFacts :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.DefectFacts.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.DefectLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.DefectOpLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.DefectCutLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.DefectPileLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.DefectActionLaw.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.FeeFacts.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.FeeFacts :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.FeeFacts.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.FeeLaw.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.MaxwellRealBound.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.MaxwellRealBound :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.MaxwellRealBound.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.PrefixBoundLaw.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.MaxwellComplexBound.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.MaxwellComplexBound :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.MaxwellComplexBound.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.PrefixBoundLaw.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.MaxwellComplexLaw.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.MaxwellComplexLaw :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.MaxwellComplexLaw.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ActionFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.TensorFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.FoldFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.PrefixProjectionLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.PrefixBoundLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.WarmFacts.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.MaxwellRealLaw.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.MaxwellRealLaw :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.MaxwellRealLaw.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ActionFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.TensorFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.FoldFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.PrefixProjectionLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.PrefixBoundLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.WarmFacts.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.MarkerBoundLaw.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.MarkerBoundLaw :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.MarkerBoundLaw.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.MaxwellRealBound.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.WarmFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.CoreFacts.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.MarkerLaw.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.MarkerLaw :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.MarkerLaw.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.MaxwellRealLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.WarmFacts.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.MaxwellDialLaw.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.MaxwellDialLaw :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.MaxwellDialLaw.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ActionFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.MaxwellFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ComparatorFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.GradeFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.DialFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.DefectFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.TensorFacts.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.MaxwellConstruction.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.MaxwellConstruction :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.MaxwellConstruction.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.PrefixProjectionLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.PrefixBoundLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.MaxwellRealLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.MaxwellRealBound.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.MaxwellComplexLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.MaxwellComplexBound.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.MarkerLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.MarkerBoundLaw.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.MaxwellSpeedLaw.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.MaxwellSpeedLaw :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.MaxwellSpeedLaw.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ActionFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.MaxwellFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ComparatorFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.GradeFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.DialFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.DefectFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.TensorFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ComplexFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.MaxwellDialLaw.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.RMaxwellSpeedLaw.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.RMaxwellSpeedLaw :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.RMaxwellSpeedLaw.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ActionFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.MaxwellFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ComparatorFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.GradeFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.DialFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.DefectFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.TensorFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ComplexFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.MaxwellDialLaw.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.SpeedFacts.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.SpeedFacts :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.SpeedFacts.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.MaxwellDialLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.RMaxwellSpeedLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.MaxwellSpeedLaw.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateLaws.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateLaws :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateLaws.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ActionFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.AmbientFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ComparatorFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ComplexFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.CoreFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.DigitBand.CropFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.DefectFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.DialFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.FeeFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.DigitBand.FiniteTailFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.FlagFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.FoldFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.FoldBaseFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.MaxwellConstruction.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.GradeFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.GradeBaseFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.MaxwellFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.RebaseFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.SeparateFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.SliceFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.SpeedFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.TailEstimateFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.TensorFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.WarmFacts.holds)
