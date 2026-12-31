module

public import OAI.NumberTheory.Langlands.TowerSpectrum
public import OAI.NumberTheory.Langlands.FundamentalCurve.PointClearAPI
public import OAI.NumberTheory.Langlands.PointInterval
public import OAI.NumberTheory.Langlands.FundamentalCurve.TowerAPI
public import OAI.NumberTheory.Langlands.LevelRegular
public import OAI.NumberTheory.Langlands.ArithmeticIntersectionsResolutionLift
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Star.LimitStar

/-! Assembly for the top level of Paper 2 fc:stack:spectrum. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith WireSys.SubRightAct

variable [HaveLieSpectrum] [TowerCompletionAPI] [LevelCoverAPI]
  [TowerRegularAPI] [Resolutions] [RegularResolutionAPI] [BasedTestAPI] [BasedLifts]

namespace Tower

variable {B : Base} [B.R.NeutralTensor] [B.Valid] (T : Tower B) [T.Valid]

theorem star : T.Star where
  top := bright _ (Level.regular (.full (T := T))) T.complete.scales T.complete.continuous
  star q := bright _ (Level.regular (.lie q)) (Level.scales (.lie q)) (Level.continuous (.lie q))
  good q := (Valid.level q).structured
  change le := HaveLieSpectrum.quotient (Valid.level _) (Valid.level _) (Valid.transition le)
  complete := T.complete

end Tower

public theorem haveSpectrum [IntervalAPI] [ClearAPI] : HaveSpectrum where
  limit T _ := T.star.specLimit
  structured := by
    intro B _ _ T _ L
    cases L with
    | full => exact T.star.structured
    | lie q => exact T.star.good q
  of_le := by
    intro B _ _ T _ L M le
    cases L <;> cases M
    · exact T.star.change le
    · exact T.star.quotient _
    · exact (Tower.Level.not_full_le_lie le).elim
    · apply QuotientPoints.of_id
      intro z
      rfl
  proj := by
    rintro B _ _ T _ G _ _ _ _ _ m f hm ⟨q,u,a,rfl⟩
    exact (T.star.quotient q).comp (a.quotientPoints (Tower.Valid.level q) hm)

end OAI.NumberTheory.Langlands.FundamentalCurve
