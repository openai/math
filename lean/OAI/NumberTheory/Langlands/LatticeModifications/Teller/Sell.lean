module

public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.DepositAPI

/-!
# The paid Passbook is equipped
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller


open Supply PIT Emission Wall
open scoped NNRat

class SellLaw : Prop where
  equipped [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {R : Roster} {S : Wall.Shape R}
    {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {p : x.Wide}
    {P : Counter S F} {D : Deposit (m.station U F) (x.wide p m) P}
    {b : x.Buttons} {j : ℕ → ℕ} :
    D.Fits b j →
    @Till.Equipped _ _ _ D.passbook.till
      (inferInstanceAs (Module ℚ≥0 P.E)) (F.light j)

theorem Deposit.Fits.equipped [SellLaw] [Serre.Available.{0}]
    {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {R : Roster} {S : Wall.Shape R}
    {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {p : x.Wide}
    {P : Counter S F} {D : Deposit (m.station U F) (x.wide p m) P}
    {b : x.Buttons} {j : ℕ → ℕ}
    (h : D.Fits b j) :
    @Till.Equipped _ _ _ D.passbook.till
      (inferInstanceAs (Module ℚ≥0 P.E)) (F.light j) :=
  SellLaw.equipped h

end OAI.NumberTheory.Langlands.LatticeModifications.Teller
