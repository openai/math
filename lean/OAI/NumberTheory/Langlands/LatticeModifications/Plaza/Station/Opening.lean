module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Open
public import OAI.NumberTheory.Langlands.LatticeModifications.Atrise.ABI

/-!
# Opening a global booking
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station
open Filter

open ArithmeticIntersections Arith Supply Solo Wall
set_option autoImplicit false

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  {W : Palace S}

variable {I : Type} {U : UFrame I} (H : Station W U)

abbrev Ticketed : Prop :=
  (Atrise.register W.hall H.P.seat.dress U H.θ.pair H.recd).ReadsTatted
    ((H.P.office H.t U).meeting H.θ 1) H.σ.Wide

variable {H} {D : Daylight S} {r : Reservoir}

lemma Prepared.opens [Atrise.RectorAPI]
    (hp : H.Prepared D r) (t : H.Ticketed) : H.Open D r := by
  have c := hp.booked.claim
  exact ⟨hp, Atrise.RectorAPI.punch W.hall H.P.seat.dress
    c.ready c.good (.inl ⟨rfl, rfl⟩) (fun _ _ _ _ => rfl) c.resonates t⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station
