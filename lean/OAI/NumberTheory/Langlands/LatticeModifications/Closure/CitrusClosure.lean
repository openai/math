module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reservoir.Citrus
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.RattleRoofClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureScreen
import OAI.NumberTheory.Langlands.LatticeModifications.TrajClosure
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quorum

/-! Citrus closure. -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall

namespace Closure

theorem citrus_basic (r : Reservoir) (h : r.Flows) : r.citrus.Basic := by
  refine r.citrus_basic_of ?_ screenAPI (fun R => @guild_sound R (flameAPI R)) h
  let := haveLocale
  intro _ _ _ _ _ l I _ _
  exact l.trace_average I

theorem citrus_grafts (r : Reservoir) : r.citrus.Grafts guild := by
  exact r.citrus_grafts_of screenAPI (fun R => @guild_sound R (flameAPI R))

end Closure
end OAI.NumberTheory.Langlands.LatticeModifications
