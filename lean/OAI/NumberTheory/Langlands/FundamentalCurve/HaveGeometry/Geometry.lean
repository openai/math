module

public import OAI.NumberTheory.Langlands.FundamentalCurve.GameLevelGeometryAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Geometry
import OAI.NumberTheory.Langlands.FundamentalCurve.GeoFeeds

/-!
Closure for ground geometry.
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

attribute [local instance] gamePrime gameLevelContact gameMarginal

public theorem HaveGeometry.proved : HaveGeometry := by
  exact { contact := fun L => L.lambdaRules, geometry := Tower.geometry }

end OAI.NumberTheory.Langlands.FundamentalCurve
