module

public import OAI.NumberTheory.Langlands.Price.RelationAPI
import OAI.NumberTheory.Langlands.DG.DeepClose
import OAI.NumberTheory.Langlands.Price.RelationProof
import OAI.NumberTheory.Langlands.Price.DeformationClosure

/-! Closure of pricing relation principle. -/

namespace OAI.NumberTheory.Langlands.Price

public theorem relationAPI_closed : RelationAPI := by
  have := DG.strictifyLaw
  have := deformation_closed
  exact proveRelationAPI

end OAI.NumberTheory.Langlands.Price
