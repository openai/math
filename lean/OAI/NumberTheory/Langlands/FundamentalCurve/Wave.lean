module

public import OAI.NumberTheory.Langlands.FundamentalCurve.PicardHave
import OAI.NumberTheory.Langlands.FundamentalCurve.Trace
import OAI.NumberTheory.Langlands.PuncturedRule
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveWaveClosure
import OAI.ArithmeticGeometry.Langlands.ArchKernel.LawProof

/-! Closure: Picard wave. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticGeometry.Langlands

public theorem havePicardWave : HavePicardWave := by
  have := havePicardTrace
  have := haveWave
  have := ArchKernel.shiftLaw
  exact Picard.punctured

end OAI.NumberTheory.Langlands.FundamentalCurve
