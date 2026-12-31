module

public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Gangway
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.BerthProof
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.CashClose
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.CloseSpark
import OAI.NumberTheory.Langlands.LatticeModifications.Chord.PlayClosure
import OAI.NumberTheory.Langlands.BookClose
import OAI.NumberTheory.Langlands.LatticeModifications.Chord.EngravingClosure
import OAI.NumberTheory.Langlands.LatticeModifications.ClosePush
import OAI.NumberTheory.Langlands.LatticeModifications.Test.CloseSlab
import OAI.NumberTheory.Langlands.LatticeModifications.CloseTill
import OAI.NumberTheory.Langlands.LatticeModifications.ClosePack
import OAI.NumberTheory.Langlands.Probe.Closure
import OAI.NumberTheory.Langlands.RFClosure

/-! Closure. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close

public theorem berth : BerthLaw := by
  have := haveCanvasLaw
  have := haveCastLaw
  have := cashLaw
  have := Teller.haveSparkLaw
  have := Chord.playLaw
  have := Lab.BookLaw.proved
  have := Chord.engravingLaw
  have := havePushLaw
  have := Test.slabLaw
  have := Price.InitialAPI.proved
  have := tillLaw
  have := havePackLaw
  have := Test.rfLaw
  exact Teller.berthLaw

end OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close
