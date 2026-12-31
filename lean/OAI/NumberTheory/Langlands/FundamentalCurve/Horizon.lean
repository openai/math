module

public import OAI.NumberTheory.Langlands.FundamentalCurve.HorizonAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Benchmarks
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Dawn
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Table
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Upstream
import OAI.NumberTheory.Langlands.PNT.Hecke

/-!
Closure `fc:binary:horizon`, `fc:binary:selection` (4).
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Tower.Level

attribute [local instance]
  gameLevelScores gameHaveCompact gameLambda

variable {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
    [SecondCountableTopology T.K]

attribute [local instance]
  PNT.primeTheorem

/-- `fc:binary:horizon`, `fc:binary:selection` (4). -/
theorem Tower.Level.horizonResult : (full (T := T)).HorizonResult := by
  exact full.horizon_result gameDawn

attribute [local instance]
  gamePack gameTable

theorem HaveHorizon.proved : HaveHorizon := by
  exact { farRules := full.far_of_wire gameDawn }

end OAI.NumberTheory.Langlands.FundamentalCurve
