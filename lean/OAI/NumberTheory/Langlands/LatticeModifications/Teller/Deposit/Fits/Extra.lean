module

public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Slug
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.DepositAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw

/-!
# Era payment can use any width coefficients
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Supply Emission Wall

namespace Teller.Deposit

variable [Serre.Available.{0}]
    {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {R : Roster} {S : Wall.Shape R}
    {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {w : x.Wide}
    {P : Counter S F} {D : Deposit (m.station U F) (x.wide w m) P}
    {b : x.Buttons} {j : ℕ → ℕ}

theorem Fits.imprinted [DayLaw] [AngleLaw] [DepositLaw] [ImprintLaw]
    (h : D.Fits b j) (c : Seal.Mode)
    {Y : Mint D.berth.B.reader.heart} (good : Y.Good 1) :
    D.berth.Imprinted (A := x.scene U F m) D.door Y c (F.light j) :=
  ImprintLaw.imprinted (h.age.choose_spec.lights c).ready
    h.served.on_ h.served.paid (h.sends.valid c) (h.sends.sold c) good

end Teller.Deposit
end OAI.NumberTheory.Langlands.LatticeModifications
