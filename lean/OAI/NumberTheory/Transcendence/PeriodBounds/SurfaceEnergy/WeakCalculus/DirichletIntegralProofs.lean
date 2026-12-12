module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus.DirichletIntegral
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus.GreenLimit
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.ImmersionExistenceProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus.Green.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus.Green :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus.Green.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.ImmersionExistence.holds)
