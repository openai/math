module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.IceblinkAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.CoreLaw.CoreClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.IceblinkProof
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Gear.Calculus.CameraClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.PanLaw.PanClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.MovePath
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.RetakeProof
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

/-! Iceblink closure. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open PIT

attribute [local instance]
  Emission.bareDepotLaw CoreLaw.proved Price.InitialAPI.proved
  Lab.BookLaw.proved Stock.stepLaw themeGrow
  MotionLaw.proved DayLaw.proved Forge.DialLaw.proved bareHand haveCastLaw haveCanvasLaw
  haveEdenLaw havePackLaw

public theorem IceblinkLaw.proved : IceblinkLaw := by
  have : Test.RFLaw := Test.rfLaw
  have := PanLaw.proved
  have := movieLaw
  have := takeLaw
  exact iceblinkLaw

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
