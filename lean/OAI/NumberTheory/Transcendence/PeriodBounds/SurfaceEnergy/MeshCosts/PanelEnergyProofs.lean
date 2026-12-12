module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.DensityRefinement
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.PanelEnergy
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.DyadicIdentities
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.PrimitiveTotalsProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.Comb.holds.{«v»} :
    OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.Comb.{«v»} :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.Comb.of_prerequisites.{«v»}
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.CuspComparison.holds.{«v»})

theorem OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.Pan.holds.{«u»} :
    OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.Pan.{«u»} :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.Pan.of_prerequisites.{«u»}
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.Sway.holds.{«u»})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.CuspComparison.holds.{«u»})
