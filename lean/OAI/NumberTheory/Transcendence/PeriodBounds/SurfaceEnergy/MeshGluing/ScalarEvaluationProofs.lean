module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.ScalarEvaluation
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.InnerRadius
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.ScalarEnergyProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.RealFillingValue.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.RealFillingValue :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.RealFillingValue.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.ScalarFillingEnergy.holds)
