module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.VHSDefs
public import OAI.NumberTheory.Transcendence.Geo.An.Plots
public import OAI.NumberTheory.Transcendence.Geo.An.Immersion
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact

/-!
# Finite fibers lemma — statement

Variant, in greater local generality than needed in the manuscript: locally the *observation*
must be the orbit of a period mapping but the data of its local system and flat connection
are not needed.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.VHS

open AlgebraicGeometry CategoryTheory Analytic Filter Topology

/-- Along every chart, the observations are locally either empty or represented by a
holomorphic horizontal period map. Its infinitesimal map should be injective at the points
of `A`. For `A` possibly empty; typically used either with all points or some selected ones. -/
def Model.Variation {X : Type*} [TopologicalSpace X] [Plots X] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] (M : Model V)
    (obs : X → Set (Fil V)) (A : Set X) : Prop :=
  ∀ {n : ℕ} (p : (Fin n → ℂ) → X) x, HolIsoAt p x →
    (∀ᶠ z in 𝓝 x, obs (p z) = ∅) ∨
    ∃ F, M.Lifts (obs ∘ p) F x ∧ (p x ∈ A → invisible F x = ⊥)

/-- Finite fibers for a horizontal period mapping with injective infinitesimal map,
even up to isometry.

For the usual situation of a polarized integral variation of pure Hodge structures:
fix the space `V` of the target (complexified) with lattice for marking data. Use as Hermitian
form the polarization paired against conjugation in the first input and scaled so the
diagonals on grade `p` have sign `(-1)^p`. Observe the Hodge filtration under all lattice
isometries to `V`. If Hodge numbers differ from target, simply return the empty observation.
-/
def FiniteFibers.{u} : Prop :=
  ∀ {k : Type} [Field k] [CharZero k] {X : Scheme.{0}} (π : X ⟶ Sp k)
    [Smooth π] [QuasiCompact π] (s : (Sp k).pt ℂ)
    {V : Type u} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (M : Model V) (obs : π.An s → Set (Fil V)) (A : Set (π.An s)),
    M.Variation obs A → ∀ β : Fil V, {x ∈ A | β ∈ obs x}.Finite

end OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
