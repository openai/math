module

public import OAI.NumberTheory.Langlands.SceneAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.ScalarArtin.ArchUnique
public import OAI.NumberTheory.Langlands.FundamentalCurve.LevelArtin

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith

/-- Rigidity from preliminary braid formulas, slots, and Lie point structure. -/
theorem rigidity [PrelimTheory] [RectangleTheory] [ArtinLevelAPI] [HaveLieSpectrum]
    [SceneAPI] (B : Base) [B.Valid] [B.R.Ambient] [B.R.Grouping] [B.R.GroupingEval]
    [TotalOnKit B.R] [SlopeTensor B.R] [EvalPointKit B.R] : B.Rigidity :=
  let ⟨_, _, _, h⟩ := SceneAPI.stage (ArtinLevelAPI.level B ScalarArtin.F)
  B.prelim.rigid (fun _ => (ArtinLevelAPI.level B _).staged)
    (ScalarArtin.arch_unique B.prelim h)

end OAI.NumberTheory.Langlands.FundamentalCurve
