module

public import OAI.NumberTheory.Transcendence.Geo.Cycle.Chow
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# Interpreting the cycle model

`X.Cycles a` are integral cycles of codimension `a` as usual. Indeed,
irreducible closed subsets correspond bijectively to points, by
generic points; the coheight is exactly codimension defined by chains.
We gave coefficient extensionality, reconstruction from finite sums
(by `Cycles.ofFn`) and finiteness.

For Chow groups via the family definition, the relations are indexed
by integral horizontal closed subschemes of X × 𝔸¹, again equivalent
to points with the prescribed properties. We spell out here, and
validate the dimension and multiplicity conventions.
-/

@[expose] public section
noncomputable section

open TopologicalSpace CategoryTheory

namespace AlgebraicGeometry.SFT

variable {k : Type} [Field k] {X : SchFT k} {a : ℕ}

/-- Closed subscheme corresponds to a family generator in codim a. -/
structure IsFamily (a : ℕ) (I : X.cylinder.X.IdealSheafData) : Prop where
  integral : IsIntegral I.subscheme
  codim : ∀ x, Maximal (· ∈ I.support) x → Order.coheight x = a
  dominant : IsDominant (I.subschemeι ≫ (snd X _).hom)

abbrev Family.faceIdeal (p : X.Family a) (n : ℕ) :=
  p.ideal.comap (X.face n).hom

end AlgebraicGeometry.SFT

namespace OAI.NumberTheory.Transcendence

open AlgebraicGeometry AlgebraicGeometry.SFT

structure ChowModel : Prop where
  family {k : Type} [Field k] {X : SchFT k} {a : ℕ}
      (I : X.cylinder.X.IdealSheafData) :
      IsFamily a I ↔ ∃ p : X.Family a, p.ideal = I
  flat {k : Type} [Field k] {X : SchFT k} {a : ℕ}
      (p : X.Family a) :
      Flat (p.ideal.subschemeι ≫ (snd X _).hom)
  coeff {k : Type} [Field k] {X : SchFT k} [Smooth X.π] {a : ℕ}
      (p : X.Family a) (n : ℕ)
      (y : (p.faceIdeal n).subscheme) (hy : IsMax y) :
      Order.coheight ((p.faceIdeal n).subschemeι y) = a ∧
        ∃ m : ℕ, 0 < m ∧
          Module.length ((p.faceIdeal n).subscheme.Os y)
            ((p.faceIdeal n).subscheme.Os y) = m ∧
          (p.eval n).coeff ((p.faceIdeal n).subschemeι y) = m
  -- Outside generic points of face support, coefficient zero by definition.
  pullback {k : Type} [Field k] {X : SchFT k} {a : ℕ}
      (p : X.Family a) (n : ℕ) :
      ∃ j, IsPullback (p.faceIdeal n).subschemeι j (X.face n).hom p.ideal.subschemeι

end OAI.NumberTheory.Transcendence
