module

public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.DepositAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneCast
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Air

/-!
# Backbeat: paired arrows across width torsion

A periodicity test across a wage window.
The input identity is on **ambient** matrices, before restricting
to high rooms. Require both compositions equal depth (one composition suffices on a single seed),
in the not-zeroed world of Fog.
The output exactness is in the play on live readings,
not just the ambient. No restriction on arrow kinds.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace PIT

open scoped Ac

variable {I D ι : Type} [AddCommGroup D] {M : Machine I}
    (B : Playbill M D ι)

variable [Serre.Available.{0}] (v : Viewer M)

def Viewer.Spin (s : Station I) {a b} (f : MX M a b) (g : MX M b a) : Prop :=
  v.airMap s f ≫ₐ v.airMap s g = (air s v.lamp).depth _

/-- Ambient matrix factorization ⇒ exact pair, precisely on live readings. -/
def Playbill.Backbeat : Prop :=
  ∀ {x y} (f : B.seeds.edge x y) (g : B.seeds.edge y x)
    {p : B.edict.Packet},
    B.roll.live x p → B.roll.live y p →
    v.Spin B.edict.st (B.edgeMX g p) (B.edgeMX f p) →
    (x = y ∨ v.Spin B.edict.st (B.edgeMX f p) (B.edgeMX g p)) →
    ExactA (B.roll.stroke f p) (B.roll.stroke g p) ∧
      ExactA (B.roll.stroke g p) (B.roll.stroke f p)

end PIT

namespace Teller

open PIT _root_.CategoryTheory DG Wall Supply Emission
open scoped Ac

variable [Serre.Available.{0}]
    {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {R : Roster} {S : Wall.Shape R}
    {y : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {W : y.Wide}
    {Q : Counter S F}
    (D : Deposit (m.station U F) (y.wide W m) Q)
    {b : y.Buttons} {j : ℕ → ℕ}

def Deposit.Backbeat : Prop :=
  D.paint.bill.Backbeat (y.wide W m) ∧
    ((y.stage U).bill F m).Backbeat (y.wide W m)

class BackbeatLaw : Prop where
  test [Serre.Available.{0}]
    {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {R : Roster} {S : Wall.Shape R}
    {y : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {W : y.Wide}
    {Q : Counter S F} {D : Deposit (m.station U F) (y.wide W m) Q}
    {b : y.Buttons} {j : ℕ → ℕ} : D.Fits b j → D.Backbeat

variable {D}

theorem Deposit.Fits.backbeat [BackbeatLaw] (h : D.Fits b j) : D.Backbeat :=
  BackbeatLaw.test h

end Teller
end OAI.NumberTheory.Langlands.LatticeModifications
