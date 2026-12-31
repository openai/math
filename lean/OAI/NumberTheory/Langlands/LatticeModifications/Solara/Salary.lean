module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solara.TracePair.Scene
public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.Dolly
public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.Created
public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.Denom
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.FanChip
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Recital

/-!
# Salaries of states

Syntax of the two measurements in pairing against the trace.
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
variable [HaveLocale] [W.Installed] [Payroll W]

/-- Salary at rank. Both inputs to pairing will be rank salaries. -/
abbrev Settings.pay {G : Face} {j : ℕ} {L : Widen H G j}
    (s : Settings c L) (mode : Seal.Mode)
    (C : Canvas (H.P.l.setting Unit)) (α : State H.g C) :=
  rankProxySalaryAt L.siting G s.caliber mode s.b s.w H.i s.pad C α

namespace TracePair

variable {ι : Type} (a : TracePair H ι)

/-- State of a segment, entering with the √v already included. -/
def marker (i : ι) : State H.g (.smooth _) :=
  (H.factor : ℂ) •
    mark H.g (created (a.segment i).request) (Plaza.fanChip (a.segment i).v H.P.l)

/-- The first input to pairing: a rank salary on X.
(The second input is a general rank salary on Y.) -/
abbrev xPay [Fintype ι] (s : Settings c a.X) (mode : Seal.Mode) :=
  s.pay mode _ (∑ i, a.marker i)

end TracePair

end OAI.NumberTheory.Langlands.LatticeModifications.Solara
