module
public import OAI.NumberTheory.Langlands.LatticeModifications.Saddle
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Glass.Echo
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Lane
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit.Call

/-! # A quartz wheel on a paid booth -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit
open PIT Supply Wall Emission Peak Cleaver _root_.CategoryTheory DG

variable [Serre.Available.{0}]
  {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {R : Roster} {S : Wall.Shape R}
  {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {p : x.Wide}
  {P : Counter S F} {D : Deposit (m.station U F) (x.wide p m) P}
  {b : x.Buttons} {j : ℕ → ℕ} {u : x.Daywheel b j m F}
  {H : F → ℚ}


abbrev post (D : Deposit (m.station U F) (x.wide p m) P) (H : F → ℚ) :=
  D.pod (x.wharf m U F) H

variable (D) in
abbrev Quartz (u : x.Daywheel b j m F) :=
  Saddle D u F.rays (x.scenery.stamp m F) 1
namespace Quartz

def glass (q : D.Quartz u) (H : F → ℚ) :
    Glass (D.post H) ((x.stage U).bill F m).studio (F.degrees j) where
  sb := north F.plainHead F.rays
  sp := north P.ledger.heading F.rays
  bare := q.bare.calibrated.pencil
  paid := q.paid.calibrated.pencil

def gear (q : D.Quartz u) (H : F → ℚ) :
    Gear (q.glass H).deck where
  move := u.reel.map

end Quartz

end OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit
