module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Scope
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.PairFocus
import OAI.NumberTheory.Langlands.BUP.UltraClosure

/-! Closure for exact observation in the fog quotient. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

public theorem ScopeAPI.proved [Serre.Available.{0}] : ScopeAPI := by
  have := BUP.law_closed
  exact scopeAPI

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
