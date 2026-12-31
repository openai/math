module

public import OAI.RepresentationTheory.Langlands.SCusp.DepthZero
import OAI.RepresentationTheory.Langlands.SCusp.Cube.DepthZeroVanishing

/-!
# Closure: DepthZero
-/

namespace OAI.RepresentationTheory.Langlands.SCusp

public theorem depthZero : DepthZero := by
  exact Cube.result

end OAI.RepresentationTheory.Langlands.SCusp
