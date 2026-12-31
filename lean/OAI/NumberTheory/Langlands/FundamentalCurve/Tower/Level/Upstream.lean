module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Play
public import OAI.NumberTheory.Langlands.FundamentalCurve.CylClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Geometry
import OAI.NumberTheory.Langlands.FundamentalCurve.Orbits
import OAI.NumberTheory.Langlands.FundamentalCurve.GeoFeeds
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveLevelScores.ShadowClosureAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveWireTransition.Transition
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSupply.Pack
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveExtraScores.Extra
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.LevelExtra
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Shift
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelSourceAPI.Source

/-!
Closures of geometric and scoring inputs.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

attribute [local instance]
  gamePrime gameLevelContact

theorem gameHaveCompact : HaveCompact := by
  exact inferInstance

theorem gameLevelScores : HaveLevelScores := by
  exact HaveLevelScores.proved

variable {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
    [SecondCountableTopology T.K] (L : T.Level)

theorem gameLambda : L.ground.LambdaRules := by
  exact L.lambdaRules

theorem gameRich : (full (T := T)).arena.Rich := by
  exact Tower.rich T

attribute [local instance] gameLevelScores

theorem gamePack : L.wires.AmpPack := by
  let := HaveSupply.proved
  infer_instance

theorem gameCompactifies : L.wires.Compactifies := by
  let := HaveExtraScores.proved
  infer_instance

theorem gameShift : L.MillShift := by
  let := HaveWireTransition.proved
  let := LevelSourceAPI.proved
  exact millShift

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
