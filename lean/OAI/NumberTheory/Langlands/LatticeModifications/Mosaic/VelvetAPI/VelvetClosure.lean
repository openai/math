module

public import OAI.NumberTheory.Langlands.LatticeModifications.VelvetAPI
public import OAI.NumberTheory.Langlands.AG.ChowConcrete
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Velvet
import OAI.NumberTheory.Langlands.AG.COneDet

/-! # VelvetAPI closure -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mosaic

open AG
open scoped Concrete

public theorem VelvetAPI.proved (k : Type) [Field k] [ChowField k] : VelvetAPI k := by
  exact Rialto.velvet_proof (fun h => c1_det h)

end OAI.NumberTheory.Langlands.LatticeModifications.Mosaic
