module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.QuantAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Quant
import OAI.NumberTheory.Langlands.Serre.AbelClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.ScopeAPI.ScopeClosure
import OAI.NumberTheory.Langlands.BUP.UltraClosure

/-! Closure for quantitative pairing. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

public theorem QuantAPI.proved : QuantAPI := by
  have := BUP.law_closed
  have := ScopeAPI.proved
  exact quantAPI

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
