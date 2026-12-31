module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Open
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Bond

/-!
# Localized bookings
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

variable (D : Daylight S) (r : Reservoir) (C : Worth.Patch S)

/-- Site with global or local mask license. -/
structure Endorsed : Prop extends H.Site D r where
  bond : H.P.Bond H.t H.θ 1 U {H.i.card} H.recd H.r C

/-- Station authorized for measurements, allowing crop. -/
structure Serves : Prop extends H.Endorsed D r C where
  punch : Pair.Illum.Punch (f := H.star) H.θ.pair U H.recd H.recipe H.σ.Wide

variable {H D r}

theorem Prepared.endorsed (hp : H.Prepared D r) : H.Endorsed D r none :=
  ⟨hp.toSite, hp.booked.bond⟩

theorem Open.serves (ho : H.Open D r) : H.Serves D r none :=
  ⟨ho.toPrepared.endorsed, ho.punch⟩


end OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station
