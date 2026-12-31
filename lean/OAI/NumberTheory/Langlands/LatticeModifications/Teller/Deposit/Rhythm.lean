module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill.Beat
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.DepositAPI

/-!
# Torsion criterion at a Wage
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Teller

open PIT Emission Supply Wall

variable [Serre.Available.{0}]
    {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {R : Roster} {S : Wall.Shape R}
    {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {p : x.Wide}
    {P : Counter S F} {D : Deposit (m.station U F) (x.wide p m) P}
    {b : x.Buttons} {j : ℕ → ℕ}

variable (D)

/-- Beat both ways: on the standing bare and paid station, in the same
wide auxiliary bookkeeping (`v := x.wide p m`).
-/
structure Deposit.Rhythm : Prop where
  paid : D.paint.bill.Beat (x.wide p m) P.footing.cone
  bare : ((x.stage U).bill F m).Beat (x.wide p m) F.cone

end Teller
end OAI.NumberTheory.Langlands.LatticeModifications
