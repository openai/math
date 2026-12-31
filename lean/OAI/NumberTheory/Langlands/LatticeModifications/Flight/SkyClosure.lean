module

public import OAI.NumberTheory.Langlands.LatticeModifications.Flight.SkyCalmAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Flight.Lift
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.LiftClosure
import OAI.NumberTheory.Langlands.Probe.Closure

/-! Sky closure. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Flight

public theorem SkyAPI.proved : SkyAPI := by
  have := Pair.LiftAPI.proved
  exact skyAPI

public theorem SkyCalmAPI.proved : SkyCalmAPI := by
  exact skyCalmAPI

end OAI.NumberTheory.Langlands.LatticeModifications.Flight
