module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LevelCoverAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.CoverProof
import OAI.NumberTheory.Langlands.FundamentalCurve.SingleLevelActionAPI.KernelClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelClosureArtin
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeSource.Source
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ClosureKernel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

public theorem LevelCoverAPI.proved : LevelCoverAPI := by
  exact @levelCover_of_apis SingleLevelActionAPI.proved scalarLevelAPI HaveTapeSource.proved
    KernelAPI.proved Arith.HaveTiltTrick.proved

end OAI.NumberTheory.Langlands.FundamentalCurve
