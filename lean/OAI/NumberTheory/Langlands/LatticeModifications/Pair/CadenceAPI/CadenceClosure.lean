module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Cadence
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Cadence.CadenceProof
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.QuantAPI.QuantClosure
import OAI.NumberTheory.Langlands.Serre.AbelClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.ScopeAPI.ScopeClosure
import OAI.NumberTheory.Langlands.BUP.UltraClosure

/-! Closure for Cadence. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

public theorem CadenceAPI.proved : CadenceAPI := by
  have := BUP.law_closed
  have := ScopeAPI.proved
  have := QuantAPI.proved
  exact Cadence.api

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
