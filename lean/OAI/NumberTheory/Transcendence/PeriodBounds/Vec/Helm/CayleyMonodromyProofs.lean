module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CayleyMonodromy
public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.UnitaryAction
public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.DiskFields
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CayleyMonodromyProof
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CayleyCoordinates

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.Vec.UnitaryActionLaws.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.Vec.UnitaryActionLaws :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.Vec.UnitaryActionLaws.of_prerequisites

theorem OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Rotation.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Rotation :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Rotation.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Vec.UnitaryActionLaws.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Helm.Four.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Helm.Four :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Helm.Four.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Rotation.holds)
