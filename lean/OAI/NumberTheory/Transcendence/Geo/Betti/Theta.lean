module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.Chart
public import OAI.NumberTheory.Transcendence.Geo.Betti.Spaces
public import OAI.NumberTheory.Transcendence.Geo.Betti.StdTheta

/-!
# Complex orientation and Thom class

Definitions independent of any purity input. In complex normal
coordinates for a closed subset S of codimension r, the orientation is
a class with support in S locally pulled back from `stdTheta`. The Thom
map cups with this class (ordinary class on the left, supported class
on the right).

For theorems see a separate module.
-/

@[expose] public section
noncomputable section

open Set Topology Filter

namespace OAI.NumberTheory.Transcendence.Betti

open Analytic

variable {X Y : Type} [TopologicalSpace X] [Plots X] [TopologicalSpace Y] [Plots Y]
  {S : Set X} {T : Set Y} {r : ℕ} {x : X}

/-- Complex normal coordinates at x: S cut out by z=0 in a product
chart with first coordinate z. -/
def NormalCoord (S : Set X) (x : X) (z : X → Fin r → ℂ) : Prop :=
  ∃ (B : Type) (_ : TopologicalSpace B) (_ : Plots B)
    (e : Chart X ((Fin r → ℂ) × B)),
    x ∈ e.source ∧
    ∀ᶠ y in 𝓝 x, (e y).1 = z y ∧ (y ∈ S ↔ z y = 0)

/-- Locally along S, complex normal coordinates of length r exist. -/
def PureNormal (r : ℕ) (S : Set X) : Prop :=
  ∀ x ∈ S, ∃ z : X → Fin r → ℂ, NormalCoord S x z

/-- Setup for the Thom isomorphism. -/
structure PureSupport (r : ℕ) (S : Set X) : Prop where
  regular : BettiRegular X
  regular_sub : BettiRegular S
  closed : IsClosed S
  normal : PureNormal r S

/-- Maps pulling back the support and, locally along S, a system
of complex normal coordinates. This formulation doesn't even require
the map to be holomorphic. -/
structure Transverse (r : ℕ) (S : Set X) (T : Set Y) (f : C(X, Y)) : Prop where
  preimage : f ⁻¹' T = S
  coord : ∀ x ∈ S, ∃ z : Y → Fin r → ℂ, NormalCoord T (f x) z ∧ NormalCoord S x (z ∘ f)

namespace Transverse

variable {f : C(X, Y)}

lemma mapsTo (h : Transverse r S T f) : MapsTo f S T := fun _ hx => h.preimage.ge hx

lemma compl (h : Transverse r S T f) : MapsTo f Sᶜ Tᶜ := fun _ hx he => hx (h.preimage.le he)

end Transverse

variable {R : Type} [CommRing R]

/-- Local normalization in coordinates z near x. -/
def ThetaAt (c : subH R Sᶜ (2*r)) (x : X) (z : X → Fin r → ℂ) : Prop :=
  ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
    ∃ g : C(U, Fin r → ℂ), (∀ y, g y = z y.val) ∧
      ∃ hg : MapsTo g (subVal U ⁻¹' Sᶜ) {0}ᶜ,
        subPull R (subVal U) (mapsTo_preimage _ Sᶜ) _ c =
          subPull R g hg _ (stdTheta R r)

/-- Test the class in every local normal coordinate system. -/
def IsTheta (r : ℕ) (S : Set X) (c : subH R Sᶜ (2*r)) : Prop :=
  ∀ x ∈ S, ∀ z, NormalCoord S x z → ThetaAt c x z

variable (R)

/-- Orientation (or Thom) class with support in S. -/
def theta (r : ℕ) (S : Set X) : subH R Sᶜ (2*r) :=
  @Classical.epsilon _ ⟨0⟩ (IsTheta r S)

variable {R} {i j : ℤ}

/-- Specification: for each class x on S given by an ordinary
cohomology class on a neighborhood, compute as the cup product of
that class with the orientation class. -/
def IsThom (r : ℕ) (S : Set X) (h : i+2*r=j)
    (L : cohom R S i →ₗ[R] subH R Sᶜ j) : Prop :=
  ∀ {U : Type} [TopologicalSpace U] {u : C(U, X)} (hu : NearSupp Sᶜ u)
    (v : C(S, U)), u.comp v = subVal S →
    ∀ x, L (pullH R v i x) = hu.cup h x (theta R r S)

variable (R)

/-- Thom map. -/
def thom (r : ℕ) (S : Set X) (h : i+2*r=j) : cohom R S i →ₗ[R] subH R Sᶜ j :=
  @Classical.epsilon _ ⟨0⟩ (IsThom r S h)

end OAI.NumberTheory.Transcendence.Betti
