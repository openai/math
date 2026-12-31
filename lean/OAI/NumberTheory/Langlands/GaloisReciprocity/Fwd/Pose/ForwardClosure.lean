module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.ForwardAPI
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Crew
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.StockClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SpCylClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.CoreAPI.ClosureCore
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ClosureGerm
import OAI.NumberTheory.Langlands.FundamentalCurve.TowerAPI.TowerAPIClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.SplitLevelAPI.SplitClosure

/-!
# Pose recovery closure
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose

open ArithmeticIntersections FundamentalCurve

theorem result : Result := by
  exact @finish stock Arith.EvalRank.proved Arith.TangentAPI.proved
    GermExactAPI.proved FloatingAPI.proved CoreAPI.proved
    TowerAPI.proved SplitLevelAPI.proved

theorem weight : Weight := Weight.of_result result

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose
