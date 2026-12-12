module

public import OAI.NumberTheory.Transcendence.Geo.An.Immersion
public import OAI.NumberTheory.Transcendence.Geo.An.SFT
public import OAI.NumberTheory.Transcendence.Geo.An.Plots
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Topology.Covering.Basic

/-!
# Analytic normalization and algebraization

Two principles toward existence of algebraic models in Shimura
uniformization: proper parametrizations; finite topological coverings.

Both will use normalization in a finite extension of the function
field of an integral variety. A single immersive analytic branch of
the right dimension through a normal point suffices to detect smoothness.
-/

public section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.Analytic

/-- Normalizing the image.

Suppose a connected manifold maps immersively to a smooth variety over
algebraically closed k, properly modulo symmetries, with image contained
in a closed irreducible subset of no larger dimension.

Then the map factors as a surjective local isomorphism (retaining
the symmetries) onto the analytification of a smooth variety,
followed by a finite morphism.
-/
class NormalizeImage : Prop where
  factor
    {k : Type} [Field k] [IsAlgClosed k]
    {X : SFT (Sp k)} [Smooth X.π] {s : (Sp k).pt ℂ}
    {M : Type} [TopologicalSpace M] [Plots M] [ConnectedSpace M] {d : ℕ}
    (hd : ∀ m : M, HasDim m d)
    (f : M → X.pt s) (himm : ∀ m, HolImmersionAt f m)
    (hp : ∀ K : Set (X.pt s), IsCompact K →
      ∃ L : Set M, IsCompact L ∧ ∀ m, f m ∈ K →
        ∃ α : M → M, Continuous α ∧ f ∘ α = f ∧ α m ∈ L)
    (hdim : ∃ z : X.X, Order.height z ≤ d ∧ ∀ m, (f m).1.support ≤ z) :
    ∃ (Y : SFT (Sp k)) (p : Y ⟶ X) (g : M → Y.pt s),
      IsIntegral Y.X ∧ Smooth Y.π ∧ topologicalKrullDim Y.X = d ∧
      IsFinite p.hom ∧ p.pt ∘ g = f ∧ Function.Surjective g ∧
      (∀ m, HolIsoAt g m) ∧ (∀ α : M → M, Continuous α → f ∘ α = f → g ∘ α = g)

/-- Riemann existence (connected case) as used for constructing
algebraic models over the algebraic numbers. -/
class FiniteRET : Prop where
  algebraize
    {k : Type} [Field k] [IsAlgClosed k] [Countable k]
    {X : SFT (Sp k)} [Smooth X.π] [ConnectedSpace X.X] {s : (Sp k).pt ℂ}
    {E : Type} [TopologicalSpace E] [ConnectedSpace E]
    (f : E → X.pt s) (hc : IsCoveringMap f) (hf : ∀ x, Set.Finite (f ⁻¹' {x})) :
    ∃ (Y : SFT (Sp k)) (p : Y ⟶ X) (e : E ≃ₜ Y.pt s),
      IsFinite p.hom ∧ Etale p.hom ∧ p.pt ∘ e = f
