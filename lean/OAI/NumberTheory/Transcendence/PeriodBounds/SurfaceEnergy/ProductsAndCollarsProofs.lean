module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.CoordinateChanges
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.ProductFormula
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.ProductsAndCollars
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.HoleEstimates
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.ProductFillings
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.ImmersionExistenceProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Shell.holds.{«u», «v», «w»} :
    OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Shell.{«u», «v», «w»} :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Shell.of_prerequisites.{«u», «v», «w»}
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.ImmersionExistence.holds)
