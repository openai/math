module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Vintner
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Open

/-!
# Issuance request at a single donor

`Priest` is a statement parametrized by the day. For any single donor
and appropriate geometry, **issue** an open station and realize
cleared pulses of every mask. Any qualified pad; and can obtain bookings also on more
general decks. The test qualification is just Fair, plus the
pad/deck qualification and countably incomplete frame.
Also explicitly requests (and allows any choice of) rank dress.

See `Vintner` for the exact form of the issued objects.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza

set_option autoImplicit false

open ArithmeticIntersections Arith Supply Solo

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S}
variable [Reamp.{0}] [Serre.Available.{0}] {I : Type}
variable [VelocityKit.{0}]

def Station.Full {U : UFrame I} (H : Station W U)
    (D : Daylight S) (r : Wall.Reservoir) : Prop :=
  ∀ (b : Bool) (v : S.FanMap), ∃ o, H.Clear D r b ⟨v, o⟩

/-- Ordinary pad/deck tests suffice; use with the fair geometry. -/
structure Vintner.Licensed (X : Vintner W) (D : Daylight S) (r : Wall.Reservoir) : Prop where
  available : Nonempty X.Suit
  viable (d : X.Suit) : (X.pulp d).Viable
  opens (d : X.Suit) {I : Type} {U : UFrame I} (i : X.Pad d U) :
    U.CI → X.Apt d i → ∃ a, (X.station d i a).Open D r
  full (d : X.Suit) {I : Type} {U : UFrame I} (i : X.Pad d U) (a : X.Recipe d i) :
    (X.station d i a).Full D r
  campaign (d : X.Suit) {I : Type} {U : UFrame I} {deck : Deck U} {m} :
    U.CI → (X.pulp d).RankDeck X.site.θ.pair.face deck m →
    ∃ a, (X.stay d).Booked X.site.t X.site.θ 1 U deck m a

def Priest (W : Palace S) (r : Wall.Reservoir) (D : Daylight S) : Prop :=
  ∀ (X : Vintner W), X.site.Fair D r X.face → X.Licensed D r

end OAI.NumberTheory.Langlands.LatticeModifications.Plaza
