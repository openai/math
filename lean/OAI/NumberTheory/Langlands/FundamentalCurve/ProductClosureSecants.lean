module

public import OAI.NumberTheory.Langlands.FundamentalCurve.WallsAPI.BuildAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.BuildProof
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelSourceAPI.Source
import OAI.NumberTheory.Langlands.FundamentalCurve.PersistenceClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.AtlasMapAPI.AtlasMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ClosureKernel
import OAI.NumberTheory.Langlands.Base.HaveHome
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalAPI.DiagonalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridgeAPI.PlaceBridgeClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.CompletionClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Atlas
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSCClosure
import OAI.NumberTheory.Langlands.RankQuotClosure

/-!
# Closure: SecantAPI
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

theorem WallsAPI.proved : WallsAPI := by
  exact @wallsAPI LevelSourceAPI.proved PersistenceAPI.proved AtlasMapAPI.proved
    KernelAPI.proved Base.haveHome Arith.DiagonalAPI.proved Arith.PlaceBridgeAPI.proved
    Arith.HaveTiltTrick.proved TowerCompletionAPI.proved HaveAtlas.proved haveSC inferInstance

theorem SecantAPI.proved : SecantAPI := by
  exact WallsAPI.proved.toSecantAPI

end OAI.NumberTheory.Langlands.FundamentalCurve
