module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Action
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.ActionEdge
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Comparator
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Complex
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Dial
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Ends
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Flag
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Fold
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Pointwise
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Rebase
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Slice
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Tail
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.TickClose
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.StateLemmas
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.FlagsBoth
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.FlagsOut
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.FlagsRotor
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.FlagsSheet
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.FoldSpin
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.MotionComplex
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.MotionDial
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.MotionEdge
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.MotionInteger
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.MotionModerate
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.MotionPerm
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.SliceNatural
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.SliceRebase
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.SliceTail
import OAI.NumberTheory.Transcendence.PeriodBounds.Arena.CalculusProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.AmbientProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.BitInsertionProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.CoreProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ComplexProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ComplexResults
import OAI.NumberTheory.Transcendence.PeriodBounds.DigitBand.FiniteTailProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ActionEdgeFacts.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ActionEdgeFacts :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ActionEdgeFacts.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.GLBase.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.RateLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.AmbientFacts.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.IntegerLaw.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.IntegerLaw :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.IntegerLaw.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.AmbientLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.CoreLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.CodeFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.RunLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.TickFacts.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.TickCloseFacts.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.TickCloseFacts :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.TickCloseFacts.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.CoreFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.TickFacts.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.DialLaw.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.DialLaw :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.DialLaw.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ActLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ActBlockLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.TickFacts.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ModerateLaw.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ModerateLaw :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ModerateLaw.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.GLBase.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.TickCloseFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.GradeLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.TensorFacts.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.SignLaw.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.SignLaw :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.SignLaw.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.AmbientLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.CoreLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.CodeFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.RunLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ActLaw.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ActionFacts.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ActionFacts :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ActionFacts.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ActLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ActBlockLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ModerateLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.IntegerLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.RunLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.RateLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.IdentityLaw.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.DialCloseLaw.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.DialCloseLaw :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.DialCloseLaw.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ModerateLaw.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.LabelModerateLaw.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.LabelModerateLaw :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.LabelModerateLaw.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ModerateLaw.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ComparatorLaw.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ComparatorLaw :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ComparatorLaw.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.AmbientFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.CoreFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.TensorFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.GradeBaseFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.GradeFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.CodeFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ActionFacts.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ComparatorRateLaw.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ComparatorRateLaw :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ComparatorRateLaw.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.AmbientFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.CoreFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.TensorFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.GradeBaseFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.GradeFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.CodeFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ActionFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ActionEdgeFacts.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.DialFacts.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.DialFacts :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.DialFacts.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.DialLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.SignLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.DialCloseLaw.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.RebaseLaw.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.RebaseLaw :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.RebaseLaw.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.AmbientFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.CoreFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.TensorFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ActionFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.GradeFacts.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.SliceLaw.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.SliceLaw :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.SliceLaw.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.AmbientFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.CoreFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.SliceComparison.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.TensorFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.GradeFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ActionFacts.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.SpinLaw.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.SpinLaw :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.SpinLaw.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.AmbientFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.BitInsertionLaws.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.CoreFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.TensorFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.FoldLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.CodeFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ActionFacts.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.WireModerateLaw.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.WireModerateLaw :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.WireModerateLaw.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ContragredientLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.LabelModerateLaw.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ComplexFacts.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ComplexFacts :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ComplexFacts.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.LabelLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.LabelBlockLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.LabelModerateLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.WireLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.WireBlockLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.WireModerateLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ContragredientLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.RealifyLaw.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.FoldFacts.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.FoldFacts :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.FoldFacts.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.FoldLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.SpinLaw.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.RebaseFacts.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.RebaseFacts :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.RebaseFacts.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.RebaseLaw.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.SliceFacts.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.SliceFacts :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.SliceFacts.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.SliceLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.SliceRateLaw.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.FlagLaw.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.FlagLaw :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.FlagLaw.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.AmbientFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.CoreFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.TensorFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.GradeFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.CodeFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ActionFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ComplexFacts.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.FlagFacts.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.FlagFacts :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.FlagFacts.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.FlagLaw.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.SectionLaw.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.SectionLaw :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.SectionLaw.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.AmbientFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.CoreFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.TensorFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.GradeBaseFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.GradeFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.CodeFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ActionFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.FlagFacts.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ComparatorFacts.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ComparatorFacts :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ComparatorFacts.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ComparatorLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ComparatorRateLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.SectionLaw.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.TailEstimateLaw.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.TailEstimateLaw :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.TailEstimateLaw.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.CoreFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.DigitBand.FiniteTailFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ComparatorFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.SliceFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.TailEstimateFacts.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.TailEstimateFacts :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.TailEstimateFacts.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.TailEstimateLaw.holds)
