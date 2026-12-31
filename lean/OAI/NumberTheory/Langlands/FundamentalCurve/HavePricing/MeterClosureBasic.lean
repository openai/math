module

public import OAI.NumberTheory.Langlands.FundamentalCurve.HavePricing
import OAI.CategoryTheory.Langlands.DiffuseClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.MeterProof

/-!
# Closure for lattice pricing
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve

public theorem HavePricing.proved : HavePricing := by
  exact proveHavePricing

end OAI.NumberTheory.Langlands.FundamentalCurve
