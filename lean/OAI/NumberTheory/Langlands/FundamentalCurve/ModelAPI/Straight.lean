module

public import OAI.NumberTheory.Langlands.FundamentalCurve.StraightTape
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelClosureArtin
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.ArtinAPI

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

public theorem ModelAPI.proved : ModelAPI := by
  exact @ModelAPI.mk TransitionAPI.proved artinLevelAPI Tape.Label.artinAPI

end OAI.NumberTheory.Langlands.FundamentalCurve
