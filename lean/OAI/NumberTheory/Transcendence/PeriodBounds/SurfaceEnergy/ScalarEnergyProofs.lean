module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.ScalarEnergy
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.ScalarReciprocity
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.ImmersionExistenceProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus.ScalarEnergyProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus.ScalarIntegralProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.ScalarFillingEnergy.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.ScalarFillingEnergy :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.ScalarFillingEnergy.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.ImmersionExistence.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus.ScalarEnergyLaws.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus.Scalar.holds)
