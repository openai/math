module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.CompatibleMaps
public import OAI.NumberTheory.Transcendence.GeometricPeriods.Core.Bases
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.FilteredConnections
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Strictness
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.ConstantRank
import OAI.NumberTheory.Transcendence.GeometricPeriods.PeriodBase.Bases

public section

theorem OAI.NumberTheory.Transcendence.GeometricPeriods.Tin.holds :
    OAI.NumberTheory.Transcendence.GeometricPeriods.Tin :=
  @OAI.NumberTheory.Transcendence.GeometricPeriods.Tin.of_prerequisites

theorem OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Clarity.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Clarity :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Clarity.of_prerequisites
    (@OAI.NumberTheory.Transcendence.GeometricPeriods.Tin.holds)
