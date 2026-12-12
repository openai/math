module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.CenterData
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.Radii
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.Centers
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.ReciprocityResults

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.CenterData.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.CenterData :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.CenterData.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.Geometry.holds)
