module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.FrameBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.Plate
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.CoverGrowth
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.LiftBoundsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CardProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.EdgePlate.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.EdgePlate :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.EdgePlate.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Portage.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.EdgeShort.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.EdgeShort :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.EdgeShort.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.EdgePlate.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.Short.holds)
