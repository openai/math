module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Craft
public import OAI.NumberTheory.Langlands.FundamentalCurve.Valid
import OAI.NumberTheory.Langlands.FundamentalCurve.Game
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Upstream
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveExtraScores.Extra
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.GroundTop

/-!
# Bench kit at levels
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level


variable {B : Base} [B.R.NeutralTensor] [B.Valid] {T : Tower B} [T.Valid]
  [SecondCountableTopology T.K]

public theorem benchKit_proved (L : T.Level) : L.BenchKit := by
  let := gameLevelScores
  let := gameHaveCompact
  let := HaveGame.proved
  let := HaveExtraScores.proved
  exact ⟨inferInstance,inferInstance,gameLambda L,inferInstance,gamePack L,inferInstance⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
