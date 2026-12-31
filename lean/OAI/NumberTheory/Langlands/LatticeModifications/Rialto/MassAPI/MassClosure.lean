module

public import OAI.NumberTheory.Langlands.LatticeModifications.BSCourt
public import OAI.NumberTheory.Langlands.AG.ChowConcrete
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Rialto.CourtAPI.CourtClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Seed

/-! # MassAPI closure -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rialto

open AG
open scoped Concrete

public theorem MassAPI.proved (k : Type) [Field k] [ChowField k] : MassAPI k := by
  have := CourtAPI.proved
  exact MassAPI.assemble seed

end OAI.NumberTheory.Langlands.LatticeModifications.Rialto
