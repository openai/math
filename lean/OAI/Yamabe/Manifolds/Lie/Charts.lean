module
public import OAI.Yamabe.Manifolds.Lie.Structure
public import OAI.Yamabe.Manifolds.Model

namespace OAI

/-!
# Lie group manifold model (definitions)

Use `open scoped LieCharts` for model instance.
-/

@[expose] public section
noncomputable section
namespace Yamabe.Manifolds
open Set Filter Topology
open scoped Yamabe.NormedInstances

universe u v

variable {G : Type*} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]

namespace LieCharts

/-- Model via left-translated exponential coordinates.
Low priority; definitionally respects binary products. -/
scoped instance (priority := 10) model : Model G (Lie G) where
  coord x y := Lie.log G (x⁻¹ * y)
  fromCoords x _ z := x * Lie.exp G z
  mark x y := x * LieGroup.mark (x⁻¹ * y)

end LieCharts

namespace Lie

open scoped LieCharts

variable {X E : Type*} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Left logarithmic derivative (within). -/
abbrev logDerivativeWithin (f : X → G) (s : Set X) (x : X) : E →L[ℝ] Lie G :=
  diffWithin f s x

/-- Left logarithmic derivative. -/
abbrev logDerivative (f : X → G) (x : X) : E →L[ℝ] Lie G :=
  diff f x

end Lie
end Yamabe.Manifolds

end

end

end OAI
