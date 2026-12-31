module

public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.AngleAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Gangway
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.EntryAPI

/-!
# Bare-to-paid tester login API
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller

open PIT Emission Supply Wall

variable [Serre.Available.{0}]
    {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
      {R : Roster} {S : Wall.Shape R}
      {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {p : x.Wide}
      {P : Counter S F} {D : Deposit (m.station U F) (x.wide p m) P}
      {b : x.Buttons} {j : ℕ → ℕ}

namespace Deposit

structure Served (D : Deposit (m.station U F) (x.wide p m) P) (n : ℕ) : Prop where
  keystone : Keystone D.layer D.office
  on_ : D.berth.On n
  paid : D.berth.Paid
  exterior : D.paint.bill.Exterior
  sent : D.paint.bill.Sent D.office
  dawn : Gantry.Dawn (m.station U F) F.plainHead P.ledger.heading (x.viewer m) D.office
  link : Nonempty (TillLink ((x.stage U).bill F m) D.paint.bill D.door F.cone P.dir.old 1)

theorem Served.polished {n} (v : D.Served n) :
    D.paint.bill.Polished P.footing.cone n :=
  v.on_.polished

end Deposit

class DepositLaw : Prop where
  served [Serre.Available.{0}]
      {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
      {R : Roster} {S : Wall.Shape R}
      {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {p : x.Wide}
      {P : Counter S F} {D : Deposit (m.station U F) (x.wide p m) P}
      {b : x.Buttons} {j : ℕ → ℕ} :
    D.Fits b j → D.Served (F.light j)

theorem Deposit.Fits.served [DepositLaw] (v : D.Fits b j) : D.Served (F.light j) :=
  DepositLaw.served v

end OAI.NumberTheory.Langlands.LatticeModifications.Teller
