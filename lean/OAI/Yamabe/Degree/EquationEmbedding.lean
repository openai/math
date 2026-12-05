module

public import OAI.Yamabe.Degree.AbsoluteCount
public import OAI.Analysis.Hilbert.Hilbertizable
public import Mathlib.Topology.Algebra.ContinuousAffineMap

namespace OAI

/-!
# Gauge problem inclusions

 Invariance under an embedding
* `Yamabe.Degree.EquationEmbedding.result`: invariance of gauge signs and absolute degrees for
  acyclic extensions.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open Function Filter
open scoped Topology ContDiff
open Yamabe.Manifolds Yamabe.Gauge Analysis.Hilbert

namespace Yamabe.Degree

variable {G H X Y X' Y' W : Type}
    [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
    [Group H] [TopologicalSpace H] [Space H] [LieGroup H]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup X'] [NormedSpace ℝ X'] [CompleteSpace X']
    [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [CompleteSpace Y']
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

variable (a : AffineAction G X) (b : SmoothRepresentation G Y) (f : X → Y)
    (a' : AffineAction H X') (b' : SmoothRepresentation H Y') (f' : X' → Y')
    (ρ : G →G H) (i : X →ᴬ[ℝ] X') (j : Y →L[ℝ] Y') (r : X' →L[ℝ] W)

/-- Criterion that `(ρ,i,j)` embed a gauge problem into another, with
no extra infinitesimal solutions or obstruction directions. The extra row
`r` fixes the extra gauge. Used for all configuration points; condition
`shield` lets us compare determinant signs even in absence of solutions.

In the theorem, assume `Lie H` hilbertizable as well. -/
structure EquationEmbedding : Prop where
  map_config : ∀ g x, i (a.act g x) = a'.act (ρ g) (i x)
  map_representation : ∀ g y, j (b.lin g y) = b'.lin (ρ g) (j y)
  map_equation : ∀ x, f' (i x) = j (f x)
  injective_h : Injective ρ.dLie
  injective_i : Injective i.contLinear
  injective_j : Injective j
  annihilates_image : ∀ v, r (i.contLinear v) = 0
  -- r fixes extra gauge
  gauge_injective : ∀ x ξ, r (a'.velocity (i x) ξ) = 0 → ξ ∈ Set.range ρ.dLie
  gauge_surjective : ∀ x w, ∃ ξ, r (a'.velocity (i x) ξ) = w
  -- modulo smaller problem, (equation,r) invertible
  augmented_injective : ∀ x v', fderiv ℝ f' (i x) v' ∈ Set.range j → r v' = 0 → v' ∈ Set.range i.contLinear
  augmented_surjective : ∀ x y' w, ∃ v', fderiv ℝ f' (i x) v' - y' ∈ Set.range j ∧ r v' = w
  -- either ker r invariant or quotient a complex
  shield : (∀ g v', r v' = 0 → r (a'.lin (ρ g) v') = 0) ∨
    ∀ x ξ, fderiv ℝ f' (i x) (a'.velocity (i x) ξ) ∈ Set.range j

/-- Conclusion of the embedding comparison theorem. -/
structure EquationEmbedding.Result (n m : ℤ) : Prop where
  index_eq : n = m
  positive_iff : ∀ g, PreservesOrientation a b f g ↔ PreservesOrientation a' b' f' (ρ g)
  degree : ∀ {K : Set X} {K' : Set X'}, (Orientable a b f ↔ Orientable a' b' f') →
    IsolatedLocus a f K → IsolatedLocus a' f' K' →
    (∀ x ∈ K, i x ∈ K') →
    (∀ x ∈ K, ∀ y ∈ K, ∀ h, a'.act h (i x) = i y → ∃ g, a.act g x = y) →
    (∀ x' ∈ K', ∃ x ∈ K, ∃ h, a'.act h (i x) = x') →
    absDegree? a b f K = absDegree? a' b' f' K'

end Yamabe.Degree

end

end

end OAI
