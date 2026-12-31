module

public import OAI.NumberTheory.Langlands.LatticeModifications.BSCourt
import OAI.NumberTheory.Langlands.LatticeModifications.Rialto.CourtProof
import OAI.NumberTheory.Langlands.AG.AmpleClosure
import OAI.NumberTheory.Langlands.AG.Grass.Closure

/-! # CourtAPI closure -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rialto

public theorem CourtAPI.proved : CourtAPI := by
  have := AG.ampleAPI
  have := AG.Grass.api
  exact CourtAPI.make

end OAI.NumberTheory.Langlands.LatticeModifications.Rialto
