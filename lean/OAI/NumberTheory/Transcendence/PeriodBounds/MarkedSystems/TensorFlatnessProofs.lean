module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.FilteredConnections
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.TensorFlatness
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Transversality
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.CompatibleMapsProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.TensorFlatnessLaws.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.TensorFlatnessLaws :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.TensorFlatnessLaws.of_prerequisites
    (@OAI.NumberTheory.Transcendence.GeometricPeriods.Tin.holds)
