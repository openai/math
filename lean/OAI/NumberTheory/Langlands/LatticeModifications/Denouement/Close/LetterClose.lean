module

public import OAI.NumberTheory.Langlands.LatticeModifications.Denouement.Letter
import OAI.NumberTheory.Langlands.LatticeModifications.Denouement.Correspondence
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close.BerthClose
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.CashClose
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.CloseSpark
import OAI.NumberTheory.Langlands.LatticeModifications.Chord.PlayClosure
import OAI.NumberTheory.Langlands.LatticeModifications.ClosePush

/-! Closure. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Denouement.Close

public theorem letter : LetterLaw := by
  have := Teller.Close.berth
  have := haveCanvasLaw
  have := haveCastLaw
  have := cashLaw
  have := Teller.haveSparkLaw
  have := Chord.playLaw
  have := havePushLaw
  exact Denouement.letterLaw

end OAI.NumberTheory.Langlands.LatticeModifications.Denouement.Close
