module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reservoir.Citrus
public import OAI.NumberTheory.Langlands.LatticeModifications.Census.Sparking
import OAI.NumberTheory.Langlands.LatticeModifications.Flicker
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.RattleRoofClosure
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.VoltageClosure

/-! Closure for calibrated vertical price. -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Closure

open Wall FieldSetup.Scope.Quake

theorem sparking (r : Reservoir) : r.citrus.Sparking := by
  refine Census.Mates.sparking r.citrus_mates (fun R => @guild_sound R (flameAPI R)) ?_
  let := voltageAPI
  intro _ _ _ _ _ _ q h
  exact VoltageAPI.spec h.orders

end OAI.NumberTheory.Langlands.LatticeModifications.Closure
