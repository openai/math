module

public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit.Fits.Extra
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Seat
import OAI.NumberTheory.Langlands.LatticeModifications.Broadside
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close
import OAI.NumberTheory.Langlands.BookClose
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.Chord.PlayClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.CloseSpark
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close.AngleClose
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close.ServiceClose

/-!
# Wide receipt closure
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

attribute [local instance]
  Price.InitialAPI.proved Lab.BookLaw.proved
  haveCanvasLaw haveCastLaw Chord.playLaw Teller.haveSparkLaw
  DayLaw.proved Teller.Close.angle Teller.Close.deposit Teller.imprintLaw

open Supply Emission Wall

namespace Teller.Deposit

variable [Serre.Available.{0}]
    {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {R : Roster} {S : Wall.Shape R}
    {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {w : x.Wide}
    {P : Counter S F} {D : Deposit (m.station U F) (x.wide w m) P}
    {b : x.Buttons} {j : ℕ → ℕ}

/-- Sealed payment in the chosen metal, using a seed quiver with
*all* display arrows between generators. Compare `imprint_any`
(native seal). For feasibility use its `priced`. -/
theorem Fits.receipt_wide
    (h : D.Fits b j) (c : Seal.Mode)
    {Y : Mint D.berth.B.reader.heart} (good : Y.Good 1)
    (p : D.berth.B.test.Feasible Y.metal.C) :
    let E := Studio.Expanse.wide D.berth.B.studio Y p
    (D.berth.tillOver Y p).Receipt (A := x.scene U F m)
      E.scene.eval (D.door.comp E.incl) c := by
  exact h.broadside c good p

/-- The wide receipt can be used even for representatives taken
first in a narrower venue. We have sale to the stage on N; entry
into the wide expanse actually carries representatives to
representatives. -/
theorem Fits.seat_wide
    (h : D.Fits b j) (c : Seal.Mode)
    {Y : Mint D.berth.B.reader.heart} (good : Y.Good 1)
    (p : D.berth.B.test.Feasible Y.metal.C)
    {N : Lab P.ι} {n : ℕ} (v : D.berth.B.studio.Valid N n)
    (s : P.dir.old.Safe (Lab.orthant F) N) (k) :
    let E := Studio.Expanse.wide D.berth.B.studio Y p
    (x.scene U F m).SeatThrough c P.dir.old E D.door k N := by
  exact h.seating c good p v s k

end Teller.Deposit
end OAI.NumberTheory.Langlands.LatticeModifications
