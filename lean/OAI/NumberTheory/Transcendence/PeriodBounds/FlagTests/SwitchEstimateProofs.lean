module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.SwitchEstimate
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.Balance
import OAI.NumberTheory.Transcendence.PeriodBounds.SectorLimits.EdgeProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.ColdWireLawProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.FiniteComparisonProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.FlagSwitchEstimates.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.FlagSwitchEstimates :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.FlagSwitchEstimates.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SectorLimits.FiniteEdge.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.PresentationLaws.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.Slate.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.ColdWireLaws.holds)
