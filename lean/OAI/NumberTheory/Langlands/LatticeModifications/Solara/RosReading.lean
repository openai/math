module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solara.Salary
public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.WideLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Solara.AnchorsReading
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Reader

/-!
# Coefficient on the Y slot

The measured change reads incidence, per ticket at each licensed offset.
Will yield a Reader on the interior — one at each ticket, not asserting
simultaneous licensing at each sample.
 -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solara

open Solo ArithmeticIntersections Arith Supply Wall AG AG.Space TraceCharge
set_option autoImplicit false

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  {W : Palace S} [Serre.Available.{0}] [Reamp.{0}]
  {I : Type} {U : UFrame I} {H : Plaza.Station W U}
  {D : Daylight S} {r : Reservoir} {c : Census}

abbrev yScene (H : Plaza.Station W U) :=
  (H.P.seat.years I).scene U H.G H.recd

abbrev ySeed (H : Plaza.Station W U) := (yScene H).seed.Obj

abbrev yRecord (H : Plaza.Station W U) (rate : ℚ) (p : H.Pulse)
    (mode : Seal.Mode) (w : ySeed H) (t : ℚ) (Z) :=
  ∃ f, Oriel.Wh (H.P.seat.lights p.o I) U H.G rate H.recd mode mode w t (B := Z) f

variable [ChowBM H.R.k] [Biv (Space H.R.k)] [Good (pt H.R.k)] [AG.Orientation H.R.k]
  [MarkActionLaws H.R.p H.R.k H.R.n H.R.E] [ChainOrientation H.R.p H.R.k H.R.n H.R.E]
  [TileOrientation H.R.p H.R.k H.R.n H.R.E] [WTProgram H.R] [ChartChow H.R.k]
  [MarkProper H.R.p H.R.k H.R.n H.R.E]
variable [HaveLocale] [W.Installed] [Payroll W] [DG.Db.Law]

namespace TracePair

variable {ι : Type} (a : TracePair H ι)
  (C : Canvas (H.P.l.setting Unit)) (α : State H.g C)

/-- Reading at ticket i (with normalization as in Exchange). -/
def coefficient (i : ι) (g : Offset S.n k) : ℂ :=
  (a.segment i).reading C α g / H.factor

end TracePair

/-- At the aperture of this ticket, with base slot and pad unchanged. -/
structure RankChange {ι : Type} (a : TracePair H ι) (D : Daylight S) (r : Reservoir)
    (i : ι) (s : Settings c a.Y) (mode : Seal.Mode)
    (C : Canvas (H.P.l.setting Unit)) (α : State H.g C) : Prop where
  seeds x : ∃ w : ySeed H, w.1.val.width = H.G.extend x ∧ Oriel.Ordinary w
  root {e : H.spool} (y : H.Y mode e) :
    Oriel.Ordinary (show ySeed H from y.O.root)
  record {p : H.Pulse} (clear : (a.ticket i).station.Clear D r false p)
      (w : ySeed H) {t} (hy : 0 ≤ t) :
    ∃ Z, yRecord H (a.ticket i).a p mode w t Z
  change {p : H.Pulse} (clear : (a.ticket i).station.Clear D r false p)
      {w : ySeed H} (ord : Oriel.Ordinary w) {t} (hy : 0 ≤ t)
      {Z} (record : yRecord H (a.ticket i).a p mode w t Z) :
    s.pay mode C α Z - s.pay mode C α (((yScene H).gen mode).obj w) =
      priceCode (mid S) t / H.P.vol * note (a.segment i).request p.v C α

end OAI.NumberTheory.Langlands.LatticeModifications.Solara
