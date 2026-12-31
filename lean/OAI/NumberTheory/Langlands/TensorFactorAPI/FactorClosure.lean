module

public import OAI.NumberTheory.Langlands.TensorFactorAPI.FactorAPI
import OAI.NumberTheory.Langlands.TensorFactor
import OAI.CategoryTheory.Langlands.DenseClosure
import OAI.CategoryTheory.Langlands.DensityClosure

/-!
# Factoring tensor functors
-/

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands

universe u

public theorem TensorFactorAPI.proved : TensorFactorAPI.{u} :=
  @TensorFactorAPI.of_dense denseExtensions tensorExtension

end OAI.NumberTheory.Langlands
