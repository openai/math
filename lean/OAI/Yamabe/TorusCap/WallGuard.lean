module

public import OAI.Yamabe.Degree.GaugeDegree

namespace OAI

/-!
# Conditional compactness/isolation
-/

@[expose] public section
noncomputable section

namespace Yamabe.TorusCap
open Yamabe.Degree Yamabe.Gauge Yamabe.Manifolds
open Set Filter Topology
open scoped ContDiff

set_option autoImplicit false

variable {G H X Y : Type}
  [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  [Group H] [TopologicalSpace H] [Space H] [LieGroup H]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [CompleteSpace X] [CompleteSpace Y]
variable {a : AffineAction G X} {b : SmoothRepresentation G Y} {f : X → Y} {i : ℤ} {A : Set X}

/-- Compact free isolated part `A ∩ T` of `T` modulo gauges. -/
structure WallGuard (a : AffineAction G X) (T A : Set X) : Prop where
  stable : a.Stable (A ∩ T)
  free : ∀ x ∈ A ∩ T, a.Free x
  compact : IsCompact (a.orbitProjection '' (A ∩ T))
  isol : ∀ x ∈ A ∩ T, ∀ᶠ y in 𝓝 x, y ∈ T → y ∈ A

end Yamabe.TorusCap

end

end

end OAI
