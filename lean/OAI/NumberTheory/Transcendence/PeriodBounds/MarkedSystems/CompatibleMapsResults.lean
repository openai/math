module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.CompatibleMaps
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.CompatibleClosure
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.CompatibleMapsProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.HorizontalClosure.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.HorizontalClosure :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.HorizontalClosure.of_prerequisites
    (@OAI.NumberTheory.Transcendence.GeometricPeriods.Tin.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Clarity.holds)
