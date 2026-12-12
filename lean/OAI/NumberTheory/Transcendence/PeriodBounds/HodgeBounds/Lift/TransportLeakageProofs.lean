module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.SlotLeakage
public import OAI.NumberTheory.Transcendence.PeriodBounds.Amplification.Axes
public import OAI.NumberTheory.Transcendence.PeriodBounds.Amplification.CenteredProduct
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.FrameBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.CompletionCost
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.TransportLeakage
import OAI.NumberTheory.Transcendence.PeriodBounds.Amplification.DiskApproximation
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.SectionCost
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.CostReduction
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.HolomorphicApproximationProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.FrameBoundsProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.Whole.Sidecar.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.Whole.Sidecar :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.Whole.Sidecar.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.Breeze.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.Purser.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.Purser :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.Purser.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.Ferry.holds.{(0+1)})

theorem OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.Rebate.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.Rebate :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.Rebate.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.Broker.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.Piermaster.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.Purser.holds)
