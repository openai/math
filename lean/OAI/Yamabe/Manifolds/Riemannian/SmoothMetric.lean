module

public import OAI.Yamabe.Manifolds.Riemannian.Metric
public import OAI.Yamabe.Manifolds.BundleTangent
public import OAI.Yamabe.Manifolds.Bundle.BundleMetric

namespace OAI

/-!
# Regularity for metrics and solder fields
-/

@[expose] public section

noncomputable section

namespace Yamabe.Manifolds

open Filter Set Topology
open scoped Yamabe.NormedInstances

variable {X : Type*} [TopologicalSpace X] [Space X]
  {E : Type*} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Riemannian

/-- A metric is good of class n if it is a positive definite smooth section. -/
abbrev SmoothMetricWithin (n : ℕ∞) (g : Riemannian X) := (tangentBundle X).SmoothFiberMetricWithin n g

abbrev SmoothMetricAt (n : ℕ∞) (g : Riemannian X) := (tangentBundle X).SmoothFiberMetricAt n g
abbrev SmoothMetricOn (n : ℕ∞) (g : Riemannian X) := (tangentBundle X).SmoothFiberMetricOn n g
abbrev SmoothMetric (n : ℕ∞) (g : Riemannian X) := (tangentBundle X).SmoothFiberMetric n g

end Riemannian

namespace Solder

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (P : VectorBundle X V)

/-- Good solder field for a vector bundle: a vector bundle isomorphism. -/
def RegularWithin (n : ℕ∞) (θ : Solder X V) (s : Set X) (x : X) : Prop :=
  ((tangentBundle X).hom P).SmoothSectionWithin n θ s x ∧ ∀ᶠ y in 𝓝[insert x s] x, (θ y).IsInvertible

def RegularAt (n : ℕ∞) (θ : Solder X V) := RegularWithin P n θ univ
def RegularOn (n : ℕ∞) (θ : Solder X V) (s : Set X) : Prop := ∀ x ∈ s, RegularWithin P n θ s x
def Regular (n : ℕ∞) (θ : Solder X V) : Prop := ∀ x, RegularAt P n θ x

end Solder

end Yamabe.Manifolds

end

end

end OAI
