module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.ErrorTolerance
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.FullBandRules
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.Interpolation.Recovery
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.UniformThresholds
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.OrientationComparisonProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.TailProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.LawsProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.FullBandDefects.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.FullBandDefects :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.FullBandDefects.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.Stove.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.DialLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.MaxwellDialLaw.holds)
