module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Splitting
import OAI.NumberTheory.Langlands.FundamentalCurve.SplitProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Backdrop.ProductClosureBackdrop
import OAI.NumberTheory.Langlands.FundamentalCurve.TowerAPI.TowerAPIClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.SplitLevelAPI.SplitClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Active
import OAI.NumberTheory.Langlands.Transverse.BaseStrongAPI.StrongClosure
import OAI.NumberTheory.Langlands.Transverse.BaseTailsAPI.BaseClosure
import OAI.CategoryTheory.Langlands.WitnessClosure
import OAI.NumberTheory.Langlands.DescentClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ClearSplitClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WireAttainClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.OptimizationAPI.Optimizers
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tests
import OAI.NumberTheory.Langlands.WireSys.EffectiveProof

/-!
# Closure: ProductSplittingAPI
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open CategoryTheory.Langlands ArithmeticIntersections

theorem ProductSplittingAPI.proved : ProductSplittingAPI := by
  exact @productSplittingAPI Tower.Backdrop.proved TowerAPI.proved SplitLevelAPI.proved
    ActiveAPI.proved Transverse.BaseStrongAPI.proved Transverse.BaseTailsAPI.proved witnessAPI
    BaseDescentAPI.proved Arith.clearSplitAPI Arith.clearAttainAPI
    OptimizationAPI.proved FiniteTestAPI.proved WireSys.effectiveTheorem

end OAI.NumberTheory.Langlands.FundamentalCurve
