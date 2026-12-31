module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Vault
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Forge
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Inputs
import OAI.NumberTheory.Langlands.FundamentalCurve.GeoFeeds
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelSourceAPI.Source
import OAI.NumberTheory.Langlands.FundamentalCurve.Atlas
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveLevelScores.ShadowClosureAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveCompression.Compression
import OAI.NumberTheory.Langlands.FundamentalCurve.BraidPrepClosure

/-! Closure, splitting mills. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

attribute [local instance]
  gameLevelContact LevelSourceAPI.proved HaveAtlas.proved
  HaveLevelScores.proved HaveCompression.proved braidPrepTheory

theorem gameVault {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
    [SecondCountableTopology T.K] (L : T.Level) : L.Vault := by
  exact Mill.vault fun ht => ht.profile_regular

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
