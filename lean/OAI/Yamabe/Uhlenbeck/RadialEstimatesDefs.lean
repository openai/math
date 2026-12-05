module
public import OAI.Yamabe.Uhlenbeck.CovariantJets
public import Mathlib.Analysis.Convex.Star

namespace OAI

/-! Predicates for radial gauge estimates. -/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

@[expose] public section

namespace Yamabe.Uhlenbeck.RadialGauge

open Manifolds Set Filter Topology
open scoped ContDiff Yamabe.NormedInstances

variable
  {G : Type} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {I : Type}

/-- Radial gauge with center c. -/
structure IsRadial (P : Bundle E4 G) (A : Connection E4 G) (c : E4)
    (g : E4 → G) (s : Set E4) : Prop where
  frame : P.SmoothFrameOn ⊤ g s
  radial : ∀ x ∈ s, P.potential g A x (x - c) = 0

/-- Eventually smooth, with all derivatives uniformly bounded.
Used on open sets. -/
structure UniformDerivatives (l : Filter I) (f : I → E4 → V) (s : Set E4) : Prop where
  smooth : ∀ᶠ i in l, ContDiffOn ℝ ∞ (f i) s
  bound : ∀ n, ∃ C : ℝ, ∀ᶠ i in l, ∀ x ∈ s, ‖iteratedFDeriv ℝ n (f i) x‖ ≤ C

end Yamabe.Uhlenbeck.RadialGauge

end

end OAI
