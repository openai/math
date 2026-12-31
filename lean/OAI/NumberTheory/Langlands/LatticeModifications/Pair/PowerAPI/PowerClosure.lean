module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.PowerAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Power
import OAI.NumberTheory.Langlands.BUP.UltraClosure
import OAI.NumberTheory.Langlands.Law.EnvelopeClosure

/-! Closure for powering. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

public theorem PowerAPI.proved [Serre.Available.{0}] : PowerAPI := by
  have := BUP.law_closed
  exact powerAPI

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
