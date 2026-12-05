module

public import OAI.Yamabe.Manifolds.Space.Smoothness
public import OAI.Yamabe.Sobolev.WeightedModes

namespace OAI

/-!
# Local Sobolev-in-space C^k-in-parameters pointwise core

Internal definition. End users see `MixedRegularityWithin`.

The pointwise core asks for a pointwise C^k family in the sense of Manifolds,
lifting locally in spatial coordinates from torus H^m. P and X need only
be spaces to state this. For most theorems X is also required to be a
manifold (possibly with boundary), dimension ≤4.
-/

@[expose] public section
noncomputable section
open Yamabe.Manifolds Set Filter Topology

namespace Yamabe.Sobolev

variable {P X E : Type*} [TopologicalSpace P] [Space P]
  [TopologicalSpace X] [Space X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace LocalProfiles

/-- Local chart test, not requiring Model typeclass. -/
def IsLocalCoordinateAt {d : ℕ} (t : X → (Fin d → ℝ)) (x : X) : Prop :=
  SmoothAt ⊤ t x ∧
  ∃ (s : Set (Fin d → ℝ)) (u : (Fin d → ℝ) → X),
    t x ∈ s ∧ UniqueDiffWithinAt ℝ s (t x) ∧ SmoothWithin ⊤ u s (t x) ∧
    (∀ᶠ y in 𝓝 x, t y ∈ s ∧ u (t y) = y) ∧
    (∀ᶠ z in 𝓝[s] (t x), t (u z) = z)

/-- Hartley reconstruction (inlined for dependency isolation). -/
def read {d : ℕ} {σ : ℝ} (v : Modes (Fin d) E σ) (t : Fin d → ℝ) : E :=
  ∑' ν : Fin d → ℤ,
    let θ := (2 * Real.pi) * ∑ i, (ν i : ℝ) * t i
    (Real.cos θ + Real.sin θ) • v.coef ν

end LocalProfiles

/-- Pointwise test (use at p ∈ s). In every local chart we have a
family of H^m profiles lifting the germ of f. -/
def LocalProfiles (k m : ℕ) (f : P → X → E) (s : Set P) (p : P) (x : X) : Prop :=
  ∀ {d : ℕ}, d ≤ 4 → ∀ t : X → (Fin d → ℝ), LocalProfiles.IsLocalCoordinateAt t x →
    ∃ g : P → Modes (Fin d) E m,
      Space.Fits k g s p ∧
      ∀ᶠ z in 𝓝[s ×ˢ univ] (p, x), LocalProfiles.read (g z.1) (t z.2) = f z.1 z.2

end Yamabe.Sobolev

end

end

end OAI
