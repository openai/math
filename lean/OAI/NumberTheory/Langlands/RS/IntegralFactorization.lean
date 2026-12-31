module

public import OAI.NumberTheory.Langlands.RS.IntegralFactorization.IntegralFactorAPI
import OAI.NumberTheory.Langlands.RS.IntegralFactorProof
import OAI.NumberTheory.Langlands.RS.ProjectionClosure

/-! Closure: IntegralFactorization. -/

public section

namespace OAI.NumberTheory.Langlands.RS

variable (F : Type) [Field F] [NumberField F]

theorem haveIntegralFactorization : IntegralFactorization F := by
  have : Projection F := haveProjection F
  exact integralFactorization_of_projection F

end OAI.NumberTheory.Langlands.RS
