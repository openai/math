module

public import OAI.NumberTheory.Langlands.RS.Projection
import OAI.NumberTheory.Langlands.RS.ProjectionReduce
import OAI.NumberTheory.Langlands.HaarProduct

/-! Projections of adelic matrix Haar to local Haar on finite sets. -/

namespace OAI.NumberTheory.Langlands.RS

public theorem haveProjection (F : Type) [Field F] [NumberField F] :
    Projection F :=
  projection_of_normalization (Adele.isProductMeasure_haar F) (eventually_stdCharacter_haar F)

end OAI.NumberTheory.Langlands.RS
