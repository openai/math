module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.MeshPrimitive
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.DyadicDensities
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.TriangleSymmetry
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.AssignedPrimitives
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.DensityExtraction
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.InvariantDensities
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.PlanarExtensionProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.PanelEnergyProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.WeakConvergenceProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.PrimitiveTotalsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.ReflectedExtensionProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.ConformalMeshesResults

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.DyadicDensities.holds.{«u»} :
    OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.DyadicDensities.{«u»} :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.DyadicDensities.of_prerequisites.{«u»}
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.CuspComparison.holds.{«u»})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.Pan.holds.{«u»})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.Peak.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.ConformalMeshes.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.InvariantDensities.holds.{«u»} :
    OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.InvariantDensities.{«u»} :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.InvariantDensities.of_prerequisites.{«u»}
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.Swivel.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.Hop.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.Sway.holds.{«u»})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.ConformalMeshes.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.Drops.holds.{«u»})

theorem OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.Mint.holds.{«u»} :
    OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.Mint.{«u»} :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.Mint.of_prerequisites.{«u»}
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.DyadicDensities.holds.{«u»})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.InvariantDensities.holds.{«u»})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.PlanarExtension.holds.{«u»})
