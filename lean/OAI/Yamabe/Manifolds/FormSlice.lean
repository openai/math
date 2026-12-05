module

public import OAI.Yamabe.Manifolds.Form.ExteriorDerivative
import OAI.Yamabe.Manifolds.ProductModel
import OAI.Yamabe.Manifolds.BundleParametricSections

namespace OAI

/-! Exterior differentiation with topological parameters. -/

public section

namespace Yamabe.Manifolds

variable {X : Type*} [TopologicalSpace X] [Space X]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Model X E]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {T : Type*} [TopologicalSpace T]
  {p : ℕ}

theorem exteriorDerivativeWithin_param (α : Form (Param T × X) V p) (s : Set (Param T × X))
    (t : Param T) (x : X) :
    exteriorDerivativeWithin α s (t,x) = exteriorDerivativeWithin (α ∘ Prod.mk t) (Prod.mk t ⁻¹' s) x := by
  unfold exteriorDerivativeWithin
  rw [diffWithin_param, tangentBundle_param]
  rfl

theorem exteriorDerivative_param (α : Form (Param T × X) V p) (t : Param T) (x : X) :
    exteriorDerivative α (t,x) = exteriorDerivative (α ∘ Prod.mk t) x :=
  exteriorDerivativeWithin_param α Set.univ t x

end Yamabe.Manifolds

end

end OAI
