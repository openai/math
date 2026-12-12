module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.TemplateSelection
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.SelectionExistence
import OAI.NumberTheory.Transcendence.PeriodBounds.SectorLimits.EdgeProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.SwitchEstimateProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.ColdWireLawProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.PointwiseBoundProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.FiniteComparisonProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.Optics.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.Optics :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.Optics.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SectorLimits.FiniteEdge.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.ColdSwitchLaws.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.Slate.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.LocalPriceBounds.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.FlagSwitchEstimates.holds)
