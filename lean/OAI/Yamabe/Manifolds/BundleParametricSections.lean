module

public import OAI.Yamabe.Manifolds.BundleTangent
import OAI.Yamabe.Manifolds.ProductModel

namespace OAI

namespace Yamabe.Manifolds

variable (T X : Type*) [TopologicalSpace T] [TopologicalSpace X] [Space X]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Model X E]

/-- Adding topological parameters doesn't affect the tangent bundle,
including the choice of local frames. -/
public theorem tangentBundle_param :
    tangentBundle (Param T × X) = (tangentBundle X).pull Prod.snd := by
  classical
  let g (d : E →L[ℝ] E) := if h : d.IsInvertible then h.choose.symm else 1
  apply Bundle.ext
  funext a b
  change g (diff (coord a) b) = g (diff (coord a.2) b.2)
  apply congrArg g
  rcases b with ⟨t,x⟩
  rw [diff, diffWithin_param]
  rfl

end Yamabe.Manifolds

end OAI
