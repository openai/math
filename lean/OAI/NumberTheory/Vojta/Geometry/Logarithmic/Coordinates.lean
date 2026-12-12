module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-!
# The usual local normal-crossings condition

To compare our representations of the headline statements with the problem's
geometric language. We express the usual étale chart definition directly with
mathlib affine space, étale morphisms and coordinate functions.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Vojta.Geometry

variable {X S : Scheme.{0}}

/-- A system of étale coordinates identifying the set with the preimage
of the union of selected coordinate hyperplanes. -/
structure CrossingChart (f : X ⟶ S) (D : Set X) {ι : Type}
    (a : X ⟶ 𝔸(ι; S)) (J : Set ι) : Prop where
  finite : _root_.Finite ι
  etale : Etale a
  over : a ≫ 𝔸(ι; S) ↘ S = f
  mem_iff : ∀ x, x ∈ D ↔ ∃ i ∈ J, a x ∉ 𝔸(ι; S).basicOpen (AffineSpace.coord S i)

/-- Étale locally, a union of coordinate hyperplanes. -/
def EtaleLocallyCrossing (f : X ⟶ S) (D : Set X) : Prop :=
  ∀ x : X, ∃ (Y : Scheme.{0}) (p : Y ⟶ X), Etale p ∧ x ∈ Set.range p ∧
    ∃ (ι : Type) (a : Y ⟶ 𝔸(ι; S)) (J : Set ι), CrossingChart (p ≫ f) (p ⁻¹' D) a J

/-- Zariski locally, a union of coordinate hyperplanes. -/
def ZariskiLocallyCrossing (f : X ⟶ S) (D : Set X) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
    ∃ (ι : Type) (a : U.toScheme ⟶ 𝔸(ι; S)) (J : Set ι),
      CrossingChart (U.ι ≫ f) (U.ι ⁻¹' D) a J

end OAI.NumberTheory.Vojta.Geometry
