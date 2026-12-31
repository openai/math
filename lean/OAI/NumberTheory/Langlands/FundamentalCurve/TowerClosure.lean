module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LevelBuild
import OAI.NumberTheory.Langlands.FundamentalCurve.Directed
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelCoverAPI.CoverClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelAttainmentAPI.LevelAttainmentClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelClosureArtin
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.SplitLevelAPI.SplitClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelExistence
import OAI.NumberTheory.Langlands.FundamentalCurve.LieClosure

namespace OAI.NumberTheory.Langlands.FundamentalCurve

public theorem LevelDirectedAPI.proved : LevelDirectedAPI := by
  exact @levelDirected_of_apis LevelCoverAPI.proved LevelAttainmentAPI.proved scalarLevelAPI
    TransitionAPI.proved SplitLevelAPI.proved

public theorem HaveTower.proved : HaveTower := by
  exact @haveTower_of_directed artinLevelAPI LevelDirectedAPI.proved SkewQuotientAPI.proved
    CentralSectionAPI.proved

end OAI.NumberTheory.Langlands.FundamentalCurve
