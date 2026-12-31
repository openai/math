module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Collar.Die.Mixture
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit.Fits.Vial
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit.Etching
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Lane.Widen

/-! # Hubs supplying pegs at the unary stock -/

public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Collar
open PIT Supply Wall Cache Emission Peak Rees Teller _root_.CategoryTheory

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {x : Years K T} {U : UFrame I} {F G : Face} {m : T.Records} {p : x.Wide}
    {r : Roster} {S : Wall.Shape r}
variable [Serre.Available.{0}]
variable {h : Perch x U F G m} {D : Collar h p S}
variable {b : x.Buttons} {n : ℕ → ℕ}
open LongBridge Lane Kiosk

variable {Z : Type}

namespace Die

variable [GeneralizedBooleanAlgebra Z] {t : Trolley h Z}
variable {v : Arena S (x.machine m)}

namespace Mix
variable {d : D.Die t} {w : D.Gears b n} {u : h.Hull Z}
variable (k : d.Mix w u)

open DG
include k

private theorem hinge : Shuttle.Hinged d.kiosk.hedge d.kiosk.viewer :=
  ⟨k.ready.hinge_guard,k.ready.hinge_bank,k.ready.hinge_eye⟩

variable [DayLaw] [Forge.DialLaw] [GridLaw] [Forge.WheelLaw]

theorem xCharge :
    Charge d.kiosk D.left D.right d.margin .X h.hedgeX (w.qy.gear D.J) where
  clock := rfl
  region := .of_forall fun _ => le_rfl
  hinge := k.hinge
  ok := w.qy.geared k.valid.ready.2 k.yFits.wallSeen.basic
  openG := rfl
  grown a := (k.xLease a).here

theorem yCharge :
    Charge d.kiosk D.left D.right d.margin .Y h.hedgeY (w.qx.gear D.H) where
  clock := rfl
  region := k.valid.layout.mono fun _ h => h.seed_le
  hinge := k.hinge
  ok := w.qx.geared k.valid.ready.1 k.xFits.wallSeen.basic
  openG := rfl
  grown a := (k.yLease a).here

variable [KrillLaw] [DepositLaw] [RoofLaw] [CastLaw]

@[expose] def xHub :
    Hub d.kiosk D.left D.right d.margin .X h.hedgeX (w.qy.gear D.J)
      (D.dx.office.reader U) D.A where
  charge := k.xCharge
  stock := ⟨_,k.xFits.officeSeen⟩
  healthy := k.xFits.healthy
  sunlit := sunlit_of k.xFits.healthy k.xFits.officeSeen.basic k.valid.margin.le
    (fun _ => (k.ready.fits.saddle.pos_x _).le)
  ρ := D.dx.berth.seed
  reel := k.xEye
  burnished := k.xFits.burnished k.xEye

@[expose] def yHub :
    Hub d.kiosk D.left D.right d.margin .Y h.hedgeY (w.qx.gear D.H)
      (D.dy.office.reader U) D.A where
  charge := k.yCharge
  stock := ⟨_,k.yFits.officeSeen⟩
  healthy := k.yFits.healthy
  sunlit := sunlit_of k.yFits.healthy k.yFits.officeSeen.basic k.valid.margin.le
    (fun _ => (k.ready.fits.saddle.pos_y _).le)
  ρ := D.dy.berth.seed
  reel := k.yEye
  burnished := k.yFits.burnished k.yEye


end Mix
end Die
end OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Collar
