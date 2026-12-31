module

public import OAI.NumberTheory.Langlands.LevelAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.TransitionProof
import OAI.NumberTheory.Langlands.FundamentalCurve.ComparisonClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelCoverAPI.CoverClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelRegularAPI.RegularClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelAttainmentAPI.LevelAttainmentClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.CoverRealizationAPI.RealizeClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelClosureArtin

namespace OAI.NumberTheory.Langlands.FundamentalCurve

public theorem SkewQuotientAPI.proved : SkewQuotientAPI := by
  exact @skewQuotient_of_pitch ActionPitchAPI.proved LevelCoverAPI.proved LevelRegularAPI.proved
    LevelAttainmentAPI.proved CoverRealizationAPI.proved

public theorem TransitionAPI.proved : TransitionAPI := by
  exact @transition_of_pitch ActionPitchAPI.proved LevelCoverAPI.proved LevelRegularAPI.proved
    LevelAttainmentAPI.proved CoverRealizationAPI.proved SameLevelAPI.proved

public theorem LevelAPI.proved : LevelAPI := by
  exact @LevelAPI.mk LevelCoverAPI.proved LevelAttainmentAPI.proved scalarLevelAPI
    SkewQuotientAPI.proved TransitionAPI.proved

end OAI.NumberTheory.Langlands.FundamentalCurve
