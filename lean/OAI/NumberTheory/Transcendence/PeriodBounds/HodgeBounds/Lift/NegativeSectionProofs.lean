module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.NegativeSection
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.Continuity
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.NegativeSectionProof
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.ContinuityProof
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CardProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.DiskLiftProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.Leadline.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.Leadline :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.Leadline.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Portage.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Hull.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.Penumbra.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.Penumbra :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.Penumbra.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Portage.holds)
