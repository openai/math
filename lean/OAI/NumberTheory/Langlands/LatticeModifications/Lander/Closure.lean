module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.LanderKit.Pack
import OAI.NumberTheory.Langlands.LatticeModifications.Lander.PackedProof
import OAI.NumberTheory.Langlands.LatticeModifications.SprintClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Lander.GroundClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Lander.PrintedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Lander.ShopClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Lander.GearClosure
import OAI.NumberTheory.Langlands.LatticeModifications.MorningLaw.CloseMorning
import OAI.NumberTheory.Langlands.LatticeModifications.Dust.WovenClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Stitch
import OAI.NumberTheory.Langlands.LatticeModifications.Lander.RoundClosure
import OAI.Logic.Langlands.RealizationClosure
import OAI.NumberTheory.Langlands.RankQuotClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Kiln.FlueClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Kiln.ThermostatClosure

/-!
# LanderKit closure
-/

public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Lander

attribute [local instance]
  sprintKit
  groundKit
  printedKit
  shopFloorKit
  gearUpKit
  MorningLaw.proved
  Dust.chartKit
  cableKit
  roundKit
  Kiln.flueClosure
  Kiln.thermostatClosure

theorem landerKit : LanderKit := by
  exact packedProof

end Lander
end OAI.NumberTheory.Langlands.LatticeModifications
