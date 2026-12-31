module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Summer
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Spring
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseSea
import OAI.NumberTheory.Langlands.DG.Db.Closure
import OAI.NumberTheory.Langlands.BUP.UltraClosure
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.WindLaw.WindClosure
import OAI.NumberTheory.Langlands.LatticeModifications.ScreenLaw.ScreenClosure
import OAI.NumberTheory.Langlands.LatticeModifications.RideLaw.RideProof

/-! # Closing the SummerLaw interface -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years

public theorem SummerLaw.proved : SummerLaw := by
  let := DayLaw.proved
  let := haveCastLaw
  let := PIT.bareHand
  let := DG.Db.law
  let := BUP.law_closed
  let := haveCanvasLaw
  let := WindLaw.proved
  let := ScreenLaw.proved
  let := RideLaw.proved
  exact summer

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years
