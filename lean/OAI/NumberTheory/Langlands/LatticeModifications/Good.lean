module
public import OAI.NumberTheory.Langlands.LatticeModifications.Locker.Armoire
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.FanMap.Tailor
public import OAI.NumberTheory.Langlands.LatticeModifications.ParTicket
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Premium

/-!
# Ticket credentials for supported exchange

A good ticket has pulses ready for an exchange in a full appointment.
A solvent ticket leaves basis coverage conditional. No claim here
to proving the actual pairing or about how much coverage it needs.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
set_option autoImplicit false

open ArithmeticIntersections Arith Supply Solo Wall AG AG.Space Plaza

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  {W : Palace S} {I : Type} {U : UFrame I}

abbrev Plaza.Station.Has (H : Plaza.Station W U) (D : Daylight S) (r : Reservoir) (b : Bool)
    (v : S.FanMap) : Prop :=
  ∃ o, H.Clear D r b ⟨v,o⟩

namespace Solara

/-- Y-credit sampled densely in the inverse of the interior. -/
def Pass (x : S.FanMap) (Ω : Anchor.Plaque S) (P : S.FanMap → Prop) : Prop :=
  interior (Ω : Set _) ⊆ closure {g | ∃ y, x.ShiftsTo y g⁻¹ ∧ P y}

omit [HaveSun] [GenericKit] [Wires.ExtensionKit] [VelocityKit] [Reamp] [Serre.Available] in
lemma Pass.mono {x : S.FanMap} {Ω : Anchor.Plaque S} {P Q : S.FanMap → Prop}
    (h : Pass x Ω P) (imp : ∀w, P w → Q w) : Pass x Ω Q := by
  apply h.trans
  apply closure_mono
  rintro g ⟨y, s, p⟩
  exact ⟨y,s,imp y p⟩

variable {H : Plaza.Station W U}
variable [ChowBM H.R.k] [Biv (Space H.R.k)] [AG.Good (pt H.R.k)] [AG.Orientation H.R.k]
  [MarkActionLaws H.R.p H.R.k H.R.n H.R.E] [ChainOrientation H.R.p H.R.k H.R.n H.R.E]
  [TileOrientation H.R.p H.R.k H.R.n H.R.E] [WTProgram H.R] [ChartChow H.R.k]

variable {Q : (H.g.shape H.g.base).Center} {s : Segment Q}

structure Ticket.Good (t : Ticket H s) (D : Daylight S)
    (r : Reservoir) (C : Worth.Patch S) (Ω : Anchor.Plaque S) : Prop where
  valid : s.request.Valid
  fares : t.station.Fares D r C
  x : t.station.Clear D r true t.pulse
  y : ∃ q, t.station.Clear D r false q
  pass : Pass s.v Ω (t.station.Has D r false)

/-- Like Good but not requiring coverage of each slot's full panel basis. -/
structure Ticket.Solvent (t : Ticket H s) (D : Daylight S)
    (r : Reservoir) (C : Worth.Patch S) (Ω : Anchor.Plaque S) : Prop where
  valid : s.request.Valid
  serves : t.station.Serves D r C
  festival : t.station.salon.flare.Festival r
  x : t.station.Clear D r true t.pulse
  y : ∃ q, t.station.Clear D r false q
  pass : Pass s.v Ω (t.station.Has D r false)

variable {D : Daylight S} {r : Reservoir} {C : Worth.Patch S} {Ω : Anchor.Plaque S}
variable {t : Ticket H s}

lemma Ticket.Good.solvent (h : t.Good D r C Ω) : t.Solvent D r C Ω :=
  ⟨h.valid, h.fares.toServes, h.fares.festival, h.x, h.y, h.pass⟩

lemma Ticket.Solvent.premium (h : t.Solvent D r C Ω) (basisX : H.p.CoversPanel H.F) :
    t.station.Premium D r C :=
  ⟨h.serves, h.festival, basisX⟩

lemma Ticket.Solvent.good (h : t.Solvent D r C Ω)
    (basisX : H.p.CoversPanel H.F) (basisY : H.p.CoversPanel H.G) :
    t.Good D r C Ω :=
  ⟨h.valid, ⟨h.premium basisX, basisY⟩, h.x, h.y, h.pass⟩

variable (H) {a : ℚ}

lemma Token.issue (t : Token s)
    (valid : s.request.Valid)
    (fares : (H.alter t.salon a).Fares D r C)
    (x : (H.alter t.salon a).Has D r true s.v)
    (y : ∃w, (H.alter t.salon a).Has D r false w)
    (pass : Pass s.v Ω ((H.alter t.salon a).Has D r false)) :
    ∃ o, Ticket.Good (H:=H) ⟨t,a,o⟩ D r C Ω := by
  obtain ⟨o, ox⟩ := x
  obtain ⟨w,o',wy⟩ := y
  exact ⟨o, valid, fares, ox, ⟨⟨w,o'⟩, wy⟩, pass⟩

lemma Token.lend (t : Token s)
    (valid : s.request.Valid)
    (serves : (H.alter t.salon a).Serves D r C)
    (festival : t.salon.flare.Festival r)
    (x : (H.alter t.salon a).Has D r true s.v)
    (y : ∃w, (H.alter t.salon a).Has D r false w)
    (pass : Pass s.v Ω ((H.alter t.salon a).Has D r false)) :
    ∃ o, Ticket.Solvent (H:=H) ⟨t,a,o⟩ D r C Ω := by
  obtain ⟨o, ox⟩ := x
  obtain ⟨w,o',wy⟩ := y
  exact ⟨o, valid, serves, festival, ox, ⟨⟨w,o'⟩, wy⟩, pass⟩

end Solara

end OAI.NumberTheory.Langlands.LatticeModifications
