module

public import OAI.NumberTheory.Langlands.Gantry
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Nacelle.Mast.GantryRide
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rollout.ToolsProof

/-! # Closure: common spectator carriage -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

theorem NacelleLaw.proved : NacelleLaw := by
  let := Rollout.tools
  constructor
  intro _
  exact ⟨{
    car := fun H _ _ _ c o h g => (Nacelle.mast H c o h g).some.car
    rides := fun w v => Nacelle.Mast.rides _ v w
  }⟩

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
