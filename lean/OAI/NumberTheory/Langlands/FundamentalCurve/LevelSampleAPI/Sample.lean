module

public import OAI.NumberTheory.Langlands.FundamentalCurve.FullSampleAPI
import OAI.NumberTheory.Langlands.ArtinLaw
import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.SampleCompletion
import OAI.NumberTheory.Langlands.ArithmeticIntersections.CoreAPI.ClosureCore

/-!
# Closure: LevelSampleAPI
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

theorem LevelSampleAPI.proved : LevelSampleAPI := by
  have := Arith.HaveCanSpec.proved
  have := CoreAPI.proved
  exact levelSampleAPI (fun B _ => B.valid_P)

end OAI.NumberTheory.Langlands.FundamentalCurve
