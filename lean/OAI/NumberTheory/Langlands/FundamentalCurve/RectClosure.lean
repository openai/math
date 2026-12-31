module

public import OAI.NumberTheory.Langlands.FundamentalCurve.RectangleTheory.RectAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Rect.RectPad
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ClosureKernel
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.GenericAPI.Generic

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

public theorem rectangleTheory : RectangleTheory := by
  let := KernelAPI.proved
  let := Jet.GenericAPI.proved
  exact Rect.both

end OAI.NumberTheory.Langlands.FundamentalCurve
