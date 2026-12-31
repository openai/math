module

public import OAI.NumberTheory.Langlands.LatticeModifications.Writ
public import OAI.NumberTheory.Langlands.AG.ChowConcrete
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Rialto.CourtAPI.CourtClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Rialto.MassAPI.MassClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Rialto.WritProof
import OAI.NumberTheory.Langlands.AG.BevAPI.BevClosure

/-! # WritAPI closure -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rialto

open AG
open scoped Concrete

public theorem WritAPI.proved (k : Type) [Field k] [ChowField k] : WritAPI k := by
  have := CourtAPI.proved
  have := MassAPI.proved k
  have := BevAPI.proved k
  exact ⟨marker_writ⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Rialto
