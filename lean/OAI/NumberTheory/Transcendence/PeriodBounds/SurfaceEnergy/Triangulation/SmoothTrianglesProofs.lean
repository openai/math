module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation.SmoothTriangles
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation.Cuts
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation.ClosedSurfaces
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation.VertexTheorem

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation.CutSurfaces.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation.CutSurfaces :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation.CutSurfaces.of_prerequisites

theorem OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation.Blue.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation.Blue :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation.Blue.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation.CutSurfaces.holds)
