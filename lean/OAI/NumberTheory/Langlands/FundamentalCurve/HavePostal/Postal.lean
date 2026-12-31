module

public import OAI.NumberTheory.Langlands.FundamentalCurve.HavePostal.PostHave
import OAI.NumberTheory.Langlands.FundamentalCurve.Postal.PostAssembly
import OAI.NumberTheory.Langlands.FundamentalCurve.FieldWaveProof
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSlice.Slice
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveProjectedMotion.OrbitClosureProjectedMotion
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveWaveClosure

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith

attribute [local instance]
  HaveSlice.proved HaveProjectedMotion.proved haveWave

public theorem HavePostal.proved : HavePostal := by
  refine { postal := ?_ }
  intro B _ T _
  have := fieldWaveContact T.K
  exact Postal.assemble T.K

end OAI.NumberTheory.Langlands.FundamentalCurve
