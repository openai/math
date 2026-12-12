module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.SurfaceCosts
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.ClosedCosts
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.HoleCost.EnergyBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.HoleCost.FieldBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.CostRules
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.MonodromyConvexity
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.ClosedComparison
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.HoleCost.FieldBoundsProof
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.Closed
import OAI.NumberTheory.Transcendence.PeriodBounds.Arena.CalculusProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.LowerSemicontinuityProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.DirichletInequalitiesProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat.HeatFieldEstimatesProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.BoundaryLawProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CutoffTransferProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.DepositProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.KernelCoversProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.SurfaceCostsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CardProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.DiskLiftProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.Bound.holds.{«u», «v»} :
    OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.Bound.{«u», «v»} :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.Bound.of_prerequisites.{«u», «v»}
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.Stock.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.ExistenceOfSamples.holds.{«u»})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.ExistenceOfSamples.holds.{«v»})

theorem OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceCostRules.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceCostRules :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceCostRules.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.Bound.holds.{(0+1), (0+1)})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Charge.holds.{(0+1)})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.PairPricing.holds.{(0+1), (0+1), (0+1)})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Spring.holds.{(0+1), (0+1)})

theorem OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Jacket.holds.{«u»} :
    OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Jacket.{«u»} :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Jacket.of_prerequisites.{«u»}
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Nets.holds.{«u»})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.SurfaceCosts.holds.{«u»})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Portage.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CoverEnergyLaws.holds.{«u»} :
    OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CoverEnergyLaws.{«u»} :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CoverEnergyLaws.of_prerequisites.{«u»}
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Hull.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Hoist.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Lub.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Nets.holds.{«u»})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.Wash.holds.{«u»})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat.Window.holds.{«u»})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.SurfaceCosts.holds.{«u»})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.ExistenceOfSamples.holds.{«u»})
