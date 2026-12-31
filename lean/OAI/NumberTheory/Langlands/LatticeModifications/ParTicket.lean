module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solara.Segment
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station

/-!
# Ticket

At a station, hold fixed all but the salon and the aperture parameter.
For exchanging a family of requests, every resulting station has
(definitionally) the *same* recipe.

`Ticket`: a token plus aperture and pulse data for the X-slot:
what it takes to *set up* the station for that segment.

No eligibility conditions here.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

set_option autoImplicit false
open ArithmeticIntersections Arith Supply Moray Solo

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
  [Reamp.{0}] [Serre.Available.{0}] {W : Palace S} {I : Type} {U : UFrame I}

abbrev Plaza.Station.alter (H : Plaza.Station W U) (salon : Salon H.g) (a : ℚ) : Plaza.Station W U :=
  { H with site := { H.site with salon, a } }

namespace Solara

structure Ticket (H : Plaza.Station W U) {Q : (H.g.shape H.g.base).Center}
    (s : Segment Q) extends Token s where
  a : ℚ
  o : H.P.seat.Opals

variable {H : Plaza.Station W U} {Q : (H.g.shape H.g.base).Center} {s : Segment Q}

abbrev Ticket.station (t : Ticket H s) : Plaza.Station W U :=
  H.alter t.toToken.salon t.a

abbrev Ticket.pulse (t : Ticket H s) : t.station.Pulse :=
  ⟨s.v, t.o⟩

end Solara
end OAI.NumberTheory.Langlands.LatticeModifications
