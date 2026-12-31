module
public import OAI.NumberTheory.Langlands.LatticeModifications.Good
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Site.Niche

/-!
# Both slots of good tickets

Eases invocation even in applications to many segments:
any one good ticket will do to prove both qualifications.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
set_option autoImplicit false

open ArithmeticIntersections Arith Supply Solo Wall AG AG.Space Plaza

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  {W : Palace S} {I : Type} {U : UFrame I}

open TraceCharge

variable {H : Plaza.Station W U}
variable [ChowBM H.R.k] [Biv (Space H.R.k)] [AG.Good (pt H.R.k)] [AG.Orientation H.R.k]
  [MarkActionLaws H.R.p H.R.k H.R.n H.R.E] [ChainOrientation H.R.p H.R.k H.R.n H.R.E]
  [TileOrientation H.R.p H.R.k H.R.n H.R.E] [WTProgram H.R] [ChartChow H.R.k]

variable {D : Daylight S} {r : Reservoir} {C : Worth.Patch S}

lemma Plaza.Station.Premium.slotX (h : H.Premium D r C) :
    SlotReady H.p H.g H.F H.θ.pair.y H.K :=
  h.toSite.slotX h.basisX

lemma Plaza.Station.Fares.slotY (h : H.Fares D r C) :
    SlotReady H.p H.g H.G H.θ.pair.x H.K :=
  h.toSite.slotY h.basisY

namespace Solara

variable {Q : (H.g.shape H.g.base).Center} {s : Segment Q} {t : Ticket H s}
variable {Ω : Anchor.Plaque S}

lemma Ticket.Good.slotX (h : t.Good D r C Ω) :
    SlotReady H.p H.g H.F H.θ.pair.y H.K :=
  h.fares.slotX

lemma Ticket.Good.slotY (h : t.Good D r C Ω) :
    SlotReady H.p H.g H.G H.θ.pair.x H.K :=
  h.fares.slotY

end Solara

end OAI.NumberTheory.Langlands.LatticeModifications
