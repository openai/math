module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reservoir.Citrus
public import OAI.NumberTheory.Langlands.LatticeModifications.Census.Sewing
import OAI.NumberTheory.Langlands.LatticeModifications.CrownGlint
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.RattleRoofClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureScreen

/-! Citrus sewing. -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Closure

open Wall

theorem sewing (r : Reservoir) : r.citrus.Sewing := by
  exact Census.Mates.sewing r.citrus_mates (fun R => @guild_sound R (flameAPI R)) screenAPI

end OAI.NumberTheory.Langlands.LatticeModifications.Closure
