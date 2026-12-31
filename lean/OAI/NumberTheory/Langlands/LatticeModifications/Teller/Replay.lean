module

public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit.Fits.Extra
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.PlaysLaw.Theater
import OAI.NumberTheory.Langlands.LatticeModifications.LinotypeMat
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close
import OAI.NumberTheory.Langlands.LatticeModifications.ClosePush
import OAI.NumberTheory.Langlands.LatticeModifications.Test.CloseSlab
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
# Linotype recovers with new payment
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

attribute [local instance]
  Price.InitialAPI.proved Lab.BookLaw.proved
  haveCanvasLaw haveCastLaw Chord.playLaw Teller.haveSparkLaw cashLaw
  DayLaw.proved Teller.Close.angle Teller.Close.deposit
  Teller.imprintLaw havePushLaw Test.slabLaw

open scoped NNRat

open Supply Emission Wall

namespace Teller.Deposit

variable [Serre.Available.{0}]
    {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {R : Roster} {S : Wall.Shape R}
    {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {w : x.Wide}
    {P : Counter S F} {D : Deposit (m.station U F) (x.wide w m) P}
    {b : x.Buttons} {j : ℕ → ℕ}

theorem Fits.playsAgain (h : D.Fits b j) {Y : Mint D.berth.B.reader.heart}
    (good : Y.Good 1) :
    letI : Module ℚ≥0 P.dir.desk.E := inferInstanceAs (Module ℚ≥0 P.E)
    ∃ p, (D.berth.logOver (A := x.scene U F m) D.door Y p).Plays (F.light j) ∧
      D.passbook.Replay (D.berth.logOver D.door Y p) (F.light j) := by
  exact h.reprise good

end Teller.Deposit

theorem Teller.playsLawProof : Teller.PlaysLaw := by
  constructor
  intro _ I K _ T R S x U F m p Q D b j h
  obtain ⟨_,hp,_⟩ := h.playsAgain (Heart.master _).toGood
  obtain ⟨_,e⟩ := h.imprint_master .finite
  rw [e]
  exact hp

end OAI.NumberTheory.Langlands.LatticeModifications
