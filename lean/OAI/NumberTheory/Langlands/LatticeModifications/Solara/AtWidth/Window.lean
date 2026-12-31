module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solara.Salary
public import OAI.NumberTheory.Langlands.LatticeModifications.Solara.Credit
public import OAI.NumberTheory.Langlands.LatticeModifications.AnchorsAnchored

/-!
# Compatibility with actual widths

We can read these salaries along the far branch, at terminal visits.
The record measurements given by trace there are at those very widths
and actual palettes.

Also a same-pad reduction (`same_salary`) and a full reduction
in the broad case via Straight.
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
variable [ChowBM H.R.k] [Biv (Space H.R.k)] [Good (pt H.R.k)] [AG.Orientation H.R.k]
  [MarkActionLaws H.R.p H.R.k H.R.n H.R.E] [ChainOrientation H.R.p H.R.k H.R.n H.R.E]
  [TileOrientation H.R.p H.R.k H.R.n H.R.E] [WTProgram H.R] [ChartChow H.R.k]
  [MarkProper H.R.p H.R.k H.R.n H.R.E]
variable [W.Installed] [Payroll W]

variable {ι : Type} (a : TracePair H ι)
  {G : Face} {j : ℕ} (L : Widen H G j)

/-- Slot credentials given by the purchase. -/
structure AtWidth (D : Daylight S) (r : Reservoir) (c : Census) : Prop where
  fit : (H.p.patch I).Fits ⊤ G H.P.face H.i
  denom : Denom c L.siting
  cut : H.p.ProxyCut H.p.pol G L.broad
  regime : RegimeAt D r c L.siting G H.K
  straight : Straight c L.siting
  stock i : TraceCharge.Stock r L.siting (a.segment i).request (a.ticket i).pkg (a.ticket i).Y

variable {a L}

namespace AtWidth

/-- Even for the whole family. -/
lemma anchored [HaveLocale] [Fintype ι] (z : AtWidth a L D r c)
    (C : Canvas (H.P.l.setting Unit)) (α : State H.g C) :
    Anchored D r c L.siting G H.K a.segment C α :=
  z.regime.anchored _ _ _ fun i => ⟨_,_,z.stock i⟩

/-- In particular, at a cleared pulse of a ticket, use the visit of
that pulse's Opal for width measurement (one ticket at a time). -/
lemma visit (z : AtWidth a L D r c)
    (i : ι) {v o}
    (h : H.p.Punch D r (a.ticket i).station.salon.pantry H.K G j v o) :
    paidAt D r L.siting G H.K (a.segment i).request v (o.visit H.P.turn) :=
  ⟨_,_,z.stock i,h⟩

lemma proxy (z : AtWidth a L D r c) :
    ∃ b, H.Proxy L.broad b :=
  let ⟨b,g,h⟩ := z.cut.reach z.fit
  ⟨b,g,h.le⟩

variable (s : Settings c L) (mode : Seal.Mode)
  (C : Canvas (H.P.l.setting Unit)) (α : State H.g C)

lemma token (z : AtWidth a L D r c) (up : mode.up) :
    TokenLaw D r L.siting G H.K mode H.i (s.pay mode C α) C α :=
  z.regime.proxy _ up s.far z.fit s.proxy.fit s.proxy.le C α

/-- Combine with `postAt_eq` for measurement at terminal visits. -/
lemma credit (z : AtWidth a L D r c) :
    H.p.Credited H.p.pol G mode s.b s.w H.i
      (postAt L.siting G s.caliber mode C α) (s.pay mode C α) :=
  postAt_credit _ _ z.denom z.cut s.far z.fit s.proxy.fit s.proxy.le C α

end AtWidth

end OAI.NumberTheory.Langlands.LatticeModifications.Solara
