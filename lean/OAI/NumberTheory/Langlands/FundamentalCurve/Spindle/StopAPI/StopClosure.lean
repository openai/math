module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Receipt
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.SparkWalk.Stock
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.SparkWalk.Walk

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

theorem StopAPI.proved : StopAPI := by
  exact ⟨SparkWalk.convex, SparkWalk.start, SparkWalk.result⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
