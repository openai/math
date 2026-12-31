module

public import OAI.NumberTheory.Langlands.LatticeModifications.Angle

/-!
# Also earning on bare heads
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller

open PIT Emission Supply Wall

namespace Deposit

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {R : Roster} {S : Wall.Shape R}
    {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {p : x.Wide}
    {P : Counter S F} {b : x.Buttons} {j : ℕ → ℕ}

def AlsoEarns (D : Deposit (m.station U F) (x.wide p m) P) : Prop :=
  ∀ {n : ℕ} (fee : Entry I P.Yaw) {Y : Fin n → I → Tokens} {E : Battery (x.machine m)}
    (f : ∀ j, StepOp (Y j) E),
    fee.yaw = 0 →
    Schedule.SetUp (m.station U F) fee Y E → D.teller.schedule.admits fee f →
    RunsFee (m.station U F) (m.station U F).Open (bareOffice F (x.viewer m)).duo
      (bareHead F) fee.width 0 (fun j => Op.ofStep (f j))

class EarnLaw : Prop where
  earn {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {R : Roster} {S : Wall.Shape R}
    {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {p : x.Wide}
    {P : Counter S F} {b : x.Buttons} {j : ℕ → ℕ}
    {D : Deposit (m.station U F) (x.wide p m) P} :
      D.Fits b j → D.AlsoEarns

theorem Fits.earn [EarnLaw] {D : Deposit (m.station U F) (x.wide p m) P}
    (h : D.Fits b j) : D.AlsoEarns :=
  EarnLaw.earn h

end Deposit
end OAI.NumberTheory.Langlands.LatticeModifications.Teller
