module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.OpenClassification.CompactCases
import OAI.NumberTheory.Langlands.FundamentalCurve.CompactProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Active
import OAI.NumberTheory.Langlands.FundamentalCurve.ProductGaloisAPI.Galois
import OAI.NumberTheory.Langlands.FundamentalCurve.ProductSplittingAPI.Splitting
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSCClosure
import OAI.NumberTheory.Langlands.Transverse.BaseStrongAPI.StrongClosure
import OAI.NumberTheory.Langlands.Transverse.BaseTailsAPI.BaseClosure
import OAI.CategoryTheory.Langlands.WitnessClosure
import OAI.NumberTheory.Langlands.WireRealizationClosure

/-! # Closure: ProductCompactAPI -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open CategoryTheory.Langlands

theorem ProductCompactAPI.proved : ProductCompactAPI := by
  exact @productCompactAPI ProductLawsAPI.proved ProductGaloisAPI.proved ProductSplittingAPI.proved
    haveSC Transverse.BaseStrongAPI.proved Transverse.BaseTailsAPI.proved witnessAPI
    HasWireExtensions.proved

end OAI.NumberTheory.Langlands.FundamentalCurve
