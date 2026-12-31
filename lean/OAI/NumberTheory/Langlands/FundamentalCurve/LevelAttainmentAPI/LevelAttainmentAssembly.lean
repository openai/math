module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.CoreAttain
public import OAI.NumberTheory.Langlands.FundamentalCurve.LevelCoverAPI
public import OAI.NumberTheory.Langlands.LevelActionAPI
public import OAI.NumberTheory.Langlands.BaseDescent
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Pricing
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CommonProof
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ClearSplitAPI
import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Witness

/-!
# Attainment at Lie levels

Assembly over the APIs from other chapters.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith

theorem LevelAttainmentAPI.of [ChargeTensorAPI] [HaveTiltTrick]
    [LimitsAPI] [DiagonalAPI] [BaseDescentAPI] [WireAttainAPI]
    [SingleLevelActionAPI] [GermSpecAPI] : LevelAttainmentAPI where
  attained B := by
    intro _ _ _ _ _ _ _ _ m hm
    have := WireAttainAPI.wires B.descentScope
    exact hm.sampleAction.D_attained (by rw [m.sample_uses]; exact hm.valid.places)
      B.descentScope.pricing B.descentScope.commonSpectators

end OAI.NumberTheory.Langlands.FundamentalCurve
