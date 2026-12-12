module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.AbsoluteGauge
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.OrientationComparison
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeGrids.BandRestriction
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.BandAverages
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Core
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Laws
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Restrictions
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.BandIntervals
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Metric
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Nesting
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.DigitArithmetic
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Stability
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Shear
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.StepComparison
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspLimits.OrderTransfer
import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Proof.Averaging
import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Proof.Core
import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Proof.TailEstimates
import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Proof.Nesting
import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Proof.Robust
import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Proof.Smith
import OAI.NumberTheory.Transcendence.PeriodBounds.Arena.CalculusProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.StabilityProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.TailProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.StepComparisonProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ComplexResults
import OAI.NumberTheory.Transcendence.PeriodBounds.LawsProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Robust.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Robust :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Verify.robustDefect_holds
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.DefectSensitivity.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateLaws.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Core.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Core :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Perform.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateLaws.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Robust.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Nesting.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Nesting :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.nesting_holds
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateLaws.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Core.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Robust.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Propagation.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Propagation :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.propagation_holds
    (@OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Core.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.BandStepComparison.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.BandStepComparison :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Boot.bandStepComparison_holds
    (@OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Core.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateLaws.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.DigitTailLaws.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Lens.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Lens :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.nestingBound_holds
    (@OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Nesting.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.DiskLaw.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.DiskLaw :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.CalibrationTest.disk_holds
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateLaws.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Robust.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Nesting.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Numeric.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Numeric :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Numeric.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Lens.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ActionFacts.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Scalars.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Scalars :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Scalars.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Numeric.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.MaxwellFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.SpeedFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ComplexFacts.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.FullBandLaws.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.FullBandLaws :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.FullBandLaws.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateLaws.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Scalars.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.BandStepComparison.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Lens.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Propagation.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.Stove.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.Stove :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.Stove.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Scalars.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.TensorFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ComplexFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ActLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ActBlockLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.MaxwellFacts.holds)
