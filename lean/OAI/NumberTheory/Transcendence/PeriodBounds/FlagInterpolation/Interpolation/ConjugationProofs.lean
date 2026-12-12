module

public import OAI.NumberTheory.Transcendence.PeriodBounds.BandTables.FullBand
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.OrientationSeparation
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.GridTransport
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeGrids.StepProfile
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.Interpolation.Conjugation
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.Interpolation.ConjugationLaws
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.OrientationComparisonProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.TransverseCharts.ConjugateFrameLaws.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.TransverseCharts.ConjugateFrameLaws :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.TransverseCharts.ConjugateFrameLaws.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.FullBandLaws.holds)
