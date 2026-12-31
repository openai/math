module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Level
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Game
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveGeometry.Geometry
import OAI.NumberTheory.Langlands.FundamentalCurve.GeoFeeds
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveLevelScores.ShadowClosureAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveColumnTest.Column
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveUnaryGates.Gates
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSupply.Pack
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveExtraScores.Extra
import OAI.NumberTheory.Langlands.FundamentalCurve.ShadeLoci

namespace OAI.NumberTheory.Langlands.FundamentalCurve

public theorem HaveCurve.proved : HaveCurve := by
  exact @HaveCurve.of_deps HaveGeometry.proved HaveGame.proved HaveLevelScores.proved
    gameLevelContact gamePrime haveLoci HaveColumnTest.proved
    HaveUnaryGates.proved HaveSupply.proved HaveExtraScores.proved

end OAI.NumberTheory.Langlands.FundamentalCurve
