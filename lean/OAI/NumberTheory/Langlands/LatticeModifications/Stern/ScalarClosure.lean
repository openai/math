module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stern.ScalarAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Stern.Assembly
import OAI.NumberTheory.Langlands.LatticeModifications.Flight.LoopClosure
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.IrisClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.HoodClosure
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseSea
import OAI.NumberTheory.Langlands.LatticeModifications.XP.ServiceClosure

/-! # Activating supplementary Stern rules -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stern

public theorem scalarAPI : ScalarAPI := by
  exact @scalarAssembly haveCastLaw XP.haveService PIT.openWater PIT.harborCore Oriel.monocleAPI
    haveCanvasLaw DayLaw.proved Oriel.hoodAPI Flight.OrbitAPI.proved

end OAI.NumberTheory.Langlands.LatticeModifications.Stern
