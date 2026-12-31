module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Season
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Win
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.ProxyPrice
public import OAI.NumberTheory.Langlands.LatticeModifications.Cryos.Gale
public import OAI.NumberTheory.Langlands.LatticeModifications.Solara.RosReading

/-!
# Target: computation of b on the two measurements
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
variable [HaveLocale] [W.Installed] [Payroll W] [DG.Db.Law]

open Pair DG

section Costs
variable (H) (G : Face) (mode : Seal.Mode)

abbrev CoreCharge :=
  ((H.P.seat.years I).venue U mode G H.recd).C.Obj → ℂ

abbrev WireGale (χ : CoreCharge H G mode) :=
  Cryos.Gale H.star mode H.p.ask G H.P.face H.i
    H.P.seat.dress.m.wire χ (mid S)

abbrev IdGale (χ : CoreCharge H G mode) :=
  let j := TFun.id H.star.H
  Cryos.Gale H.star mode H.p.ask G H.P.face H.i j χ (mid S) ∧ j.HC

abbrev ConstantBora (χ : CoreCharge H G mode) :=
  Cryos.Bora H.star mode H.p.ask G H.P.face H.i (TFun.id H.star.H) χ (fun _ => χ)

end Costs

variable [ChowBM H.R.k] [Biv (Space H.R.k)] [Good (pt H.R.k)] [AG.Orientation H.R.k]
  [MarkActionLaws H.R.p H.R.k H.R.n H.R.E] [ChainOrientation H.R.p H.R.k H.R.n H.R.E]
  [TileOrientation H.R.p H.R.k H.R.n H.R.E] [WTProgram H.R] [ChartChow H.R.k]
  [MarkProper H.R.p H.R.k H.R.n H.R.E]

variable {ι : Type} [Fintype ι] (a : TracePair H ι)

abbrev TracePair.price (i : ι) (s : Settings c a.X) (mode : Seal.Mode) :
    CoreCharge H H.F mode :=
  (a.ticket i).station.prixProxy a.X.broad s.pad mode (a.ticket i).pulse
    s.b s.w s.caliber.d s.caliber.k

structure XCost (s : Settings c a.X) (mode : Seal.Mode) : Prop where
  wins i : (a.ticket i).station.Win mode (a.ticket i).pulse (a.lift i) (a.price i s mode)
  salary i : s.pay mode _ (a.marker i) = H.factor • a.price i s mode
  sum : a.xPay s mode = ∑ i, s.pay mode _ (a.marker i)
  gale : WireGale H H.F mode (a.xPay s mode)
  earned : IdGale H H.F mode (a.xPay s mode)
  bora : ConstantBora H H.F mode (a.xPay s mode)
  lit {e : H.spool} (x : H.X mode e) : Deal.Lit H.bank x.hall (a.xPay s mode)

structure YCost (s : Settings c a.Y) (mode : Seal.Mode)
    (C : Canvas (H.P.l.setting Unit)) (α : State H.g C) : Prop where
  gale : WireGale H H.G mode (s.pay mode C α)
  lit {e : H.spool} (y : H.Y mode e) :
    H.P.seat.dress.m.wire.HC ∨ IdGale H H.G mode (s.pay mode C α) →
    Deal.Lit H.bank y.hall (s.pay mode C α)

open _root_.MeasureTheory

def Computation (s : Settings c a.X) (t : Settings c a.Y) (mode : Seal.Mode)
    (C : Canvas (H.P.l.setting Unit)) (α : State H.g C) : Prop :=
  ∀ {e : H.spool} (y : H.Y mode e) (x : H.X mode e),
    Deal.Lit H.bank y.hall (t.pay mode C α) →
    (H.dealAt a.patch.area y x).color H.bank (Plaza.reverse H.P.l a.Ω)
      (t.pay mode C α) (a.xPay s mode) =
      H.κ * ∫ g in (a.Ω : Set (Offset S.n k)), ∑ i, a.coefficient C α i g
         ∂(Offset.Haar S.n k S.b)

end OAI.NumberTheory.Langlands.LatticeModifications.Solara
