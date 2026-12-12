module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Stability
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.Interpolation.FiniteBand
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.Interpolation.Interpolants
import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Proof.Robust
import OAI.NumberTheory.Transcendence.PeriodBounds.Arena.CalculusProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.DefectSensitivity.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.DefectSensitivity :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Verify.defectLipschitz_holds
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds)
