module
public import OAI.NumberTheory.Langlands.LatticeModifications.Good
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Shoreline

/-!
# Wallet: receipt plus credit on Y-shifts

* `Ticket.Backed`: eligible payment of X and approval of Y over any set
  of authorized shifts. For succinct user qualification in exchange,
  even *outside* supported exchange; also for a family of requests.
* `Token.back`: assembler.
* `Token.wallet`: **footprint**. Once we stay in a market and pay X,
  we get all this directly from clearance issuance in-market:
  **any** Y-shift regardless of how acquired.

No billing interpretation here, no solver.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solara
set_option autoImplicit false

open ArithmeticIntersections Arith Supply Solo Wall AG AG.Space Plaza

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  {W : Palace S} {I : Type} {U : UFrame I}

variable {H : Plaza.Station W U}
variable [ChowBM H.R.k] [Biv (Space H.R.k)] [AG.Good (pt H.R.k)] [AG.Orientation H.R.k]
  [MarkActionLaws H.R.p H.R.k H.R.n H.R.E] [ChainOrientation H.R.p H.R.k H.R.n H.R.E]
  [TileOrientation H.R.p H.R.k H.R.n H.R.E] [WTProgram H.R] [ChartChow H.R.k]

variable {Q : (H.g.shape H.g.base).Center} {s : Segment Q}
variable {D : Daylight S} {r : Reservoir} {C : Worth.Patch S}

/-- Both broad and thin; like `Solvent` but with supply on any requested shift without
any assumption here about the shift set. -/
structure Ticket.Backed (t : Ticket H s) (D : Daylight S)
    (r : Reservoir) (C : Worth.Patch S) (Yask : S.FanMap → Prop) : Prop where
  valid : s.request.Valid
  serves : t.station.Serves D r C
  festival : t.station.salon.flare.Festival r
  x : t.station.Clear D r true t.pulse
  y : ∃ q, t.station.Clear D r false q
  paid {g w} : s.v.ShiftsTo w g → Yask w → t.station.Has D r false w

variable {Yask : S.FanMap → Prop}

lemma Ticket.Backed.solvent {t : Ticket H s} (h : t.Backed D r C Yask)
    {Ω} (pass : Pass s.v Ω Yask) : t.Solvent D r C Ω := by
  refine ⟨h.valid, h.serves, h.festival, h.x, h.y, pass.trans (closure_mono ?_)⟩
  rintro g ⟨w,sh,q⟩
  exact ⟨w,sh,h.paid sh q⟩

variable (H) {a : ℚ}

lemma Token.back (t : Token s)
    (valid : s.request.Valid)
    (serves : (H.alter t.salon a).Serves D r C)
    (festival : t.salon.flare.Festival r)
    (x : (H.alter t.salon a).Has D r true s.v)
    (y : ∃ w, (H.alter t.salon a).Has D r false w)
    (paid : ∀ {g w}, s.v.ShiftsTo w g → Yask w → (H.alter t.salon a).Has D r false w) :
    ∃ o, Ticket.Backed (H:=H) ⟨t,a,o⟩ D r C Yask := by
  obtain ⟨o,ox⟩ := x
  obtain ⟨w,p,py⟩ := y
  exact ⟨o,valid,serves,festival,ox,⟨⟨w,p⟩,py⟩,paid⟩

lemma Token.wallet (t : Token s)
    (valid : s.request.Valid)
    (serves : (H.alter t.salon a).Serves D r C)
    (festival : t.salon.flare.Festival r)
    (y : ∃ w, (H.alter t.salon a).Has D r false w)
    {market} (tides : FieldSetup.Tides market)
    (front : s.v.front ⊆ market)
    {Ask : Bool → S.FanMap → Prop}
    (credit : ∀ b (w:S.FanMap), w.front ⊆ market → Ask b w → (H.alter t.salon a).Has D r b w)
    (x : Ask true s.v) :
    ∃ o, Ticket.Backed (H:=H) ⟨t,a,o⟩ D r C (Ask false) :=
  Token.back H t valid serves festival (credit true _ front x) y
    fun shift => credit false _ (shift.2.sweep tides front)

end OAI.NumberTheory.Langlands.LatticeModifications.Solara
