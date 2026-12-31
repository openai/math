module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Cadence.CadenceCut
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Cadence.CadenceCutProof
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.QuantAPI.QuantClosure
import OAI.NumberTheory.Langlands.Serre.AbelClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.ScopeAPI.ScopeClosure
import OAI.NumberTheory.Langlands.BUP.UltraClosure

/-! Closure for listening through cuts. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Cadence

public theorem CutAPI.proved : CutAPI := by
  have := BUP.law_closed
  have := ScopeAPI.proved
  have := QuantAPI.proved
  exact cutApi

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Cadence
