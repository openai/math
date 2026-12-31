module

public import OAI.RepresentationTheory.Langlands.SCusp.SelfTwist
import OAI.RepresentationTheory.Langlands.SCusp.PositiveTwist
import OAI.RepresentationTheory.Langlands.SCusp.DepthZeroClosure
import OAI.RepresentationTheory.Langlands.SCusp.FrequencyClosure

/-!
# Closure: SelfTwist
-/

namespace OAI.RepresentationTheory.Langlands.SCusp

public theorem selfTwist : SelfTwist := by
  constructor
  intro K _ _ _ ψ hψ σ hr hd hm
  have dz := depthZero
  have := frequency K
  exact has_twist hψ hr hd hm

end OAI.RepresentationTheory.Langlands.SCusp
