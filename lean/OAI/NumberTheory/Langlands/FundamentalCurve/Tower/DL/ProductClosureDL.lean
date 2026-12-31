module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.DL.ProductDL
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.DLStructureProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.DLSectionsProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.DLGaloisProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Active
import OAI.NumberTheory.Langlands.FundamentalCurve.CompletionClosure
import OAI.NumberTheory.Langlands.WireRealizationClosure
import OAI.NumberTheory.Langlands.RankQuotClosure
import OAI.NumberTheory.Langlands.Transverse.BaseStrongAPI.StrongClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.ProductClosureSecants
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSCClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelSourceAPI.Source
import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.InterpolationClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.PersistenceClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ClosureKernel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.OptimizationAPI.Optimizers
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tests
import OAI.NumberTheory.Langlands.FundamentalCurve.Atlas
import OAI.NumberTheory.Langlands.FundamentalCurve.ProductCompactAPI.Compact
import OAI.NumberTheory.Langlands.FundamentalCurve.ProductGaloisAPI.Galois
import OAI.NumberTheory.Langlands.FundamentalCurve.ProductSplittingAPI.Splitting

/-! # Closure: DL -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ArithmeticIntersections

theorem DL.proved {B : Base} [B.Valid] (T : Tower B) [T.Valid] : T.DL := by
  have := haveSC
  have s := @dlStructure _ _ T _ _ ActiveAPI.proved TowerCompletionAPI.proved
    HasWireRealizations.proved HasWireExtensions.proved inferInstance
    Transverse.BaseStrongAPI.proved SecantAPI.proved
  exact {
    toDLStructure := s
    toDLSections := @dlSections _ _ T _ _ inferInstance LevelSourceAPI.proved
      TapeMap.PhaseAPI.proved Arith.HaveTiltTrick.proved Arith.HaveCanSpec.proved
      PersistenceAPI.proved KernelAPI.proved OptimizationAPI.proved FiniteTestAPI.proved
      HaveAtlas.proved s
    galois := @dLGalois _ _ ProductCompactAPI.proved ProductGaloisAPI.proved ProductLawsAPI.proved
      ProductSplittingAPI.proved Transverse.BaseStrongAPI.proved _ T _
  }

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
