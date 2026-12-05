module

public import OAI.Yamabe.Manifolds.Bundle.VectorBundle
public import OAI.Yamabe.Manifolds.Model

namespace OAI

@[expose] public section
noncomputable section
namespace Yamabe.Manifolds

variable (X : Type*) {E : Type*} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
/-- Raw tangent bundle, with fibers identified via centered coordinates. Its frame around
`x` uses the inverse differential of that coordinate map. Off the patch the differential
may be singular; as usual the frame away from the center's neighborhood is immaterial. -/
def tangentBundle : VectorBundle X E :=
  ⟨fun x y => if h : (diff (coord x) y).IsInvertible then h.choose.symm else 1⟩

end Yamabe.Manifolds

end

end

end OAI
