module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.Speed
import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.SpeedBounds
import OAI.NumberTheory.Transcendence.PeriodBounds.LawsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Helm.CayleyMonodromyProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.Vec.MoreSpeed.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.Vec.MoreSpeed :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.Vec.MoreSpeed.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateLaws.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Vec.UnitaryActionLaws.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Speed.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Speed :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Speed.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateLaws.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Vec.UnitaryActionLaws.holds)
