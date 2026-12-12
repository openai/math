module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ModeEstimates.Rates
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ModeEstimates.RatesProof
import OAI.NumberTheory.Transcendence.VolumeComparison.Concentration.BudgetTransferProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Stave.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Stave :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.modeRates_holds
    (@OAI.NumberTheory.Transcendence.VolumeComparison.Concentration.Staff.holds)
