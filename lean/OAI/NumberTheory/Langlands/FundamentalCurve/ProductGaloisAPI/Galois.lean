module

public import OAI.NumberTheory.Langlands.FundamentalCurve.GaloisAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.GaloisProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Backdrop.ProductClosureBackdrop
import OAI.NumberTheory.Langlands.FundamentalCurve.Active
import OAI.NumberTheory.Langlands.Transverse.BaseStrongAPI.StrongClosure
import OAI.NumberTheory.Langlands.Transverse.BaseTailsAPI.BaseClosure
import OAI.CategoryTheory.Langlands.WitnessClosure
import OAI.NumberTheory.Langlands.WireSys.EffectiveProof

/-! # Closure: ProductGaloisAPI -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open CategoryTheory.Langlands

theorem ProductGaloisAPI.proved : ProductGaloisAPI := by
  exact @productGaloisAPI Tower.Backdrop.proved ProductLawsAPI.proved
    Transverse.BaseStrongAPI.proved Transverse.BaseTailsAPI.proved witnessAPI
    WireSys.effectiveTheorem

end OAI.NumberTheory.Langlands.FundamentalCurve
