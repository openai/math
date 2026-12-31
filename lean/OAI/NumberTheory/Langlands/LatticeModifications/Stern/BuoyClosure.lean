module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stern.BuoyAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Stern.Registry
import OAI.NumberTheory.Langlands.LatticeModifications.Flight.LoopClosure
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.IrisClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.HoodClosure
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseSea
import OAI.NumberTheory.Langlands.LatticeModifications.XP.ServiceClosure

/-! # Activating high test reflection -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stern

attribute [local instance]
  haveCastLaw XP.haveService PIT.openWater PIT.harborCore Oriel.monocleAPI
  haveCanvasLaw DayLaw.proved Oriel.hoodAPI Flight.OrbitAPI.proved

public theorem buoyAPI : BuoyAPI := by
  exact { active := fun hb c w => buoy hb c w }

end OAI.NumberTheory.Langlands.LatticeModifications.Stern
