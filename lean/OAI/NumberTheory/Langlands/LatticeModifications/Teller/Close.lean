module

public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit.Fits.Extra
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Printing
import OAI.NumberTheory.Langlands.BookClose
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.Chord.PlayClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.CloseSpark
import OAI.NumberTheory.Langlands.LatticeModifications.CashClose
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close.AngleClose
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close.ServiceClose

/-!
# Linotype closure wiring
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

attribute [local instance]
  Price.InitialAPI.proved Lab.BookLaw.proved
  haveCanvasLaw haveCastLaw Chord.playLaw Teller.haveSparkLaw cashLaw
  DayLaw.proved Teller.Close.angle Teller.Close.deposit

theorem Teller.imprintLaw : Teller.ImprintLaw := by
  exact Teller.giveImprintLaw

attribute [local instance] Teller.imprintLaw

open Supply Emission Wall

namespace Teller.Deposit

variable [Serre.Available.{0}]
    {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {R : Roster} {S : Wall.Shape R}
    {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {w : x.Wide}
    {P : Counter S F} {D : Deposit (m.station U F) (x.wide w m) P}
    {b : x.Buttons} {j : ℕ → ℕ}

theorem Fits.imprint_any
    (h : D.Fits b j) (c : Seal.Mode)
    {Y : Mint D.berth.B.reader.heart} (good : Y.Good 1) :
    D.berth.Imprinted (A := x.scene U F m) D.door Y c (F.light j) := by
  exact h.imprinted c good

theorem Fits.imprint_master
    (h : D.Fits b j) (c : Seal.Mode) :
    ∃ r : D.berth.Imprinted (A := x.scene U F m) D.door D.berth.mint c (F.light j),
      D.passbook = D.berth.logOver D.door D.berth.mint r.priced.feasible := by
  exact ⟨h.imprint_any c (Heart.master _).toGood,D.berth.passbook_eq _ _ _⟩

end Teller.Deposit
end OAI.NumberTheory.Langlands.LatticeModifications
