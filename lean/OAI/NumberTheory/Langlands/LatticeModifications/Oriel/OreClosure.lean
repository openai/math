module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Assay
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.OreProof
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.IrisClosure
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseSea
import OAI.NumberTheory.Langlands.LatticeModifications.XP.ServiceClosure

/-! # Wiring: OreLaw -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

attribute [local instance]
  haveCastLaw
  haveCanvasLaw
  XP.haveService
  Oriel.monocleAPI
  PIT.openWater
  PIT.harborCore

theorem oreLaw : OreLaw := by
  exact Oriel.oreProof

end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
