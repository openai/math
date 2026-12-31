module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stern.Heart
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.IrisClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.HoodClosure
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseSea
import OAI.NumberTheory.Langlands.LatticeModifications.XP.ServiceClosure

/-! # Common hearts -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stern

public theorem commonHearts : CommonHearts := by
  exact @commonHeartsAssembly haveCastLaw XP.haveService PIT.openWater PIT.harborCore
    Oriel.monocleAPI haveCanvasLaw DayLaw.proved Oriel.hoodAPI

end OAI.NumberTheory.Langlands.LatticeModifications.Stern
