module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.WidthCost
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.FrameBounds
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.CostReduction
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.Transit
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.NegativeSectionProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CardProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.Broker.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.Broker :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.Broker.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.Leadline.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.Piermaster.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.Piermaster :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.Piermaster.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Portage.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.Leadline.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.Penumbra.holds)
