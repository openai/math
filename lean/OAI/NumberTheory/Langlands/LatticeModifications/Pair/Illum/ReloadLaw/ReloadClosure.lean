module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.ReloadAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.CoreLaw.CoreClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.ReloadProof
import OAI.NumberTheory.Langlands.Law.CoreClosure
import OAI.NumberTheory.Langlands.Stock.StepProof
import OAI.NumberTheory.Langlands.BookClose
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Stitch
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.MotionLaw.MotionClosure
import OAI.NumberTheory.Langlands.RFClosure
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.CloseEden
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.DialLaw.CloseDial
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseSea
import OAI.NumberTheory.Langlands.LatticeModifications.ClosePack

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open PIT

attribute [local instance]
  Emission.bareDepotLaw CoreLaw.proved Price.InitialAPI.proved
  Lab.BookLaw.proved Stock.stepLaw themeGrow
  MotionLaw.proved DayLaw.proved Forge.DialLaw.proved bareHand haveCastLaw haveCanvasLaw
  haveEdenLaw havePackLaw

public theorem ReloadLaw.proved : ReloadLaw := by
  have : Test.RFLaw := Test.rfLaw
  exact reloadLaw

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
