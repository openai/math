module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.PriceCap
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Shade
import OAI.NumberTheory.Langlands.EN.EmitterClosure

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT

theorem shadeJoinAPI (B : Bank) [B.OK] : ShadeJoinAPI B := by
  have := EN.emMetricTheorem
  exact shadeJoin B

end OAI.NumberTheory.Langlands.WeightMonodromy.MT
