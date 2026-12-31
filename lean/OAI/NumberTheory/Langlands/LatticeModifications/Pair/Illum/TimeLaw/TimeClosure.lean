module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Time
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.CoreLaw.CoreClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Ringing
import OAI.NumberTheory.Langlands.Law.CoreClosure
import OAI.NumberTheory.Langlands.Stock.StepProof
import OAI.NumberTheory.Langlands.BookClose
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.PowerAPI.PowerClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Stitch
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.ClipProof
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.MotionLaw.MotionClosure
import OAI.NumberTheory.Langlands.RFClosure
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.CloseEden
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.DialLaw.CloseDial
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseSea
import OAI.NumberTheory.Langlands.LatticeModifications.ClosePack
import OAI.NumberTheory.Langlands.Calibration.FlashAPI.FlashClosure

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open PIT

attribute [local instance]
  Emission.bareDepotLaw CoreLaw.proved Price.InitialAPI.proved
  BUP.Law.proved Lab.BookLaw.proved Stock.stepLaw themeGrow
  MotionLaw.proved DayLaw.proved Forge.DialLaw.proved bareHand haveCastLaw haveCanvasLaw
  haveEdenLaw havePackLaw

public theorem TimeLaw.proved : TimeLaw := by
  have : Test.RFLaw := Test.rfLaw
  have : ClipLaw := clipLaw
  have : TipLaw := {
    kindle := by
      intro N _ _ _ _ _ join _ _ p P reg lit factor ψ adm small
      have := Calibration.FlashAPI.proved join
      exact Calibration.FlashAPI.spark p reg factor lit adm small
  }
  exact timeLaw PowerAPI.proved

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
