module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.TapAPI
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Direct.FiniteProof
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Bank.TapProof
import OAI.NumberTheory.Langlands.EN.EmitterClosure

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT

open EN

attribute [local instance] EN.emHeatTheorem

theorem finiteAPI (G : Geo finiteKit) [Control G] [Split G] : FiniteAPI G := by
  exact Direct.finiteProof

theorem tapAPI (B : Bank) [B.OK] : TapAPI B := by
  have := finiteAPI B.geo
  exact B.tapProof

end OAI.NumberTheory.Langlands.WeightMonodromy.MT
