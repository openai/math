module

public import Mathlib.Analysis.Calculus.ContDiff.Defs

namespace OAI

/-!
# Domains and families for extension from wedges
-/

@[expose] public section
noncomputable section

namespace Yamabe.Manifolds
open Set Filter Topology

variable {E F P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace P]

/-- Locally a finite intersection of closed half-spaces with common
strictly inward direction. Only faces through `x` needed. -/
def IsWedgeAt (s : Set E) (x : E) : Prop :=
  ∃ (I : Finset (E →L[ℝ] ℝ)) (v : E), (∀ i ∈ I, 0 < i v) ∧
    ∀ᶠ y in 𝓝 x, y ∈ s ↔ ∀ i ∈ I, i x ≤ i y

/-- A parametric family of Cⁿ maps on a subset, with derivatives
jointly continuous through the boundary. Intended for
`UniqueDiffOn` domains. -/
def ParametricOn (n : ℕ∞) (f : P → E → F) (u : Set P) (s : Set E) : Prop :=
  (∀ p ∈ u, ContDiffOn ℝ n (f p) s) ∧
  ∀ k : ℕ, (k : ℕ∞) ≤ n →
    ContinuousOn (fun z : P × E => iteratedFDerivWithin ℝ k (f z.1) s z.2) (u ×ˢ s)

end Yamabe.Manifolds

end

end

end OAI
