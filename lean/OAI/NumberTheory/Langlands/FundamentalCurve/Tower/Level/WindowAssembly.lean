module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.WindowTests
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.WireTrial
public import OAI.NumberTheory.Langlands.LevelRegular
public import OAI.NumberTheory.Langlands.FundamentalCurve.TowerAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI
public import OAI.NumberTheory.Langlands.Base.Coherent

/-! Assemble window laws. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith Watch

variable [RankQuotients.{0}] [EvalRank] [ChamberGrade] [RangeAPI] [HaveCanSpec]
    [RegularResolutionAPI] [ResolutionAPI false] [BasedLiftAPI false] [BasedTestAPI]
    [TowerCompletionAPI] [TowerRegularAPI] [LevelCoverAPI]
    {B : Base} [B.Valid] [SlopeTensor B.R]
    {T : Tower B} [T.Valid] (L : T.Level) [L.CompactLaws] [L.LongWindow]

theorem windowLaws : L.TrialLaws ∧ L.WireTrialLaws := by
  have h := L.regular.horiz_good false (by simp)
  have : L.H.IsDense := h.dense
  have : L.TrialLaws := trialLaws fun z => L.scales.translate_rank h.toValid z
  exact ⟨this,wireTrialLaws h.toValid L.scales⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
