module

public import OAI.NumberTheory.Langlands.FundamentalCurve.SourceAPI
import OAI.NumberTheory.Langlands.ArtinLaw
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.SourceLawsProof
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelSampleAPI.Sample
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeSource.Source
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ClosureGerm
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ClosureKernel
import OAI.NumberTheory.Langlands.BaseAmbient
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.Profile.CylApprox

/-!
# Closure: LevelSourceAPI
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

theorem LevelSourceAPI.proved : LevelSourceAPI := by
  have := Arith.HaveCanSpec.proved
  have := Arith.HaveTiltTrick.proved
  have := LevelSampleAPI.proved
  have := GermAPI.proved
  have := KernelAPI.proved
  have := HaveTapeSource.proved
  exact @levelSourceAPI _ _ _ _ (fun B _ => inferInstance)
    (fun B _ => B.valid_P) Profile.dense_cyl

end OAI.NumberTheory.Langlands.FundamentalCurve
