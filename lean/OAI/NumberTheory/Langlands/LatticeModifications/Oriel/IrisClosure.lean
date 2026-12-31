module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Iris
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Altitude
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.IrisProof
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.ClosePack
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseSea
import OAI.NumberTheory.Langlands.RFClosure
import OAI.NumberTheory.Langlands.LatticeModifications.XP.ServiceClosure

/-! # Wiring: MonocleAPI, IrisAPI -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

attribute [local instance]
  XP.haveService
  PIT.openWater
  PIT.harborCore
  haveCanvasLaw
  havePackLaw
  Test.rfLaw
  haveCastLaw
  DayLaw.proved

theorem monocleAPI : MonocleAPI := by
  exact Oriel.monocleProof

theorem irisAPI : IrisAPI := by
  exact Oriel.irisProof

end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
