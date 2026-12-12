module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.CostBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.DirichletInequalities
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.Descent
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.DifferentialDataProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.Stock.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.Stock :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.Stock.of_prerequisites

theorem OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.Tune.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.Tune :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.Tune.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.Foundations.holds.{0, 0})
