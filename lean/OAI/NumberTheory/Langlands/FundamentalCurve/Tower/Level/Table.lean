module

public import OAI.NumberTheory.Langlands.FundamentalCurve.GameLevelAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Benchmarks
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Upstream

/-!
Closure `fc:binary:selection` (1)–(3).
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

attribute [local instance]
  gameLevelScores gameHaveCompact gameLambda haveCylRules

variable {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
    [SecondCountableTopology T.K] (L : T.Level)

theorem gameTable : L.Table := by
  exact L.table_of_shift L.gameShift

attribute [local instance]
  gamePack gameTable

/-- `fc:binary:selection` (1)–(3). -/
theorem selectionResult : L.SelectionResult := by
  exact L.selection_result

attribute [local instance]
  gameRich gameCompactifies

/-- `fc:binary:compact`. -/
theorem compactResult : (full (T := T)).CompactResult := by
  exact full.compact_result full.selectionResult

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
