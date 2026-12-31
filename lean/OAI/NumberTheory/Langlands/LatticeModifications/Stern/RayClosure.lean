module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stern.RayAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Stern.Ray
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.IrisClosure
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseSea
import OAI.NumberTheory.Langlands.LatticeModifications.XP.ServiceClosure

/-! # Activating ray criterion -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stern

public theorem rayAPI : RayAPI := by
  exact @ray haveCastLaw XP.haveService PIT.openWater PIT.harborCore Oriel.monocleAPI
    haveCanvasLaw DayLaw.proved

end OAI.NumberTheory.Langlands.LatticeModifications.Stern
