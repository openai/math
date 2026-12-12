module

public import OAI.NumberTheory.Vojta.Geometry.Exceptional.LogGeneralType
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.Algebra.Algebra.Rat

/-!
# Theorem C, strong Bombieri–Lang and integral points

The statement below quantifies over K, X, D and K' as in Theorem C.
See the geometric definitions shared with Theorem B, in particular the
description and properties of `exceptional` (see `ExceptionalLocusTheorem`).

* Part (i): finiteness of K'-valued points (that is,
  K-morphisms Spec K' → X) landing in the complement of `exceptional`,
  when D is empty.
* Part (ii):
  * The inclusion A ⊆ K' with Frac A = K' is given by an algebra structure
    with `IsFractionRing`.
  * M is the A-model (𝒰).
  * We quantify over the identification of M_{K'} with (X ∖ D)_{K'}:
    an isomorphism of the corresponding pullbacks commuting with
    projection to Spec K'.
  * We assert finiteness for the **sections** over Spec A (𝒰(A))
    whose generic value, via the identification, avoids `exceptional`.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Limits

namespace OAI.NumberTheory.Vojta.Geometry

/-- Sections of f. -/
def sectionsOf {X Y : Scheme.{0}} (f : X ⟶ Y) :=
  { s : Y ⟶ X // s ≫ f = 𝟙 Y }

/-- Base change of a section s along a. -/
def sectionBC {X Y T : Scheme.{0}} {f : X ⟶ Y} (s : sectionsOf f) (a : T ⟶ Y) :
    T ⟶ pullback f a :=
  pullback.lift (a ≫ s.val) (𝟙 T) (by rw [Category.assoc, s.property]; simp)

def IntegralFinitenessTheorem : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] (_ : (⊤ : IntermediateField ℚ K).FG)
    {X : Scheme.{0}} (π : X ⟶ Sp K) [GeometricallyIntegral π] [IsProjective π]
    (D : Set X) (hD : IsClosed D) (_ : D ≠ Set.univ) (_ : GeomLogGeneral π D)
    {K' : Type} [Field K'] [Algebra K K'] (_ : (⊤ : IntermediateField K K').FG),
    let good := (exceptional π D)ᶜ
    let incl := Sp.map (algebraMap K K')
    -- (i)
    (D = ∅ → Set.Finite {x : Sp K' ⟶ X | x ≫ π = incl ∧ Set.range x ⊆ good}) ∧
    -- (ii)
    ∀ {A : Type} [CommRing A] [Algebra.FiniteType ℤ A] [Algebra A K'] [IsFractionRing A K']
      {M : Scheme.{0}} (m : M ⟶ Sp A) [IsSeparated m] [LocallyOfFiniteType m] [QuasiCompact m],
      let generic := Sp.map (algebraMap A K')
      let W : X.Opens := ⟨Dᶜ, hD.isOpen_compl⟩
      ∀ (e : pullback m generic ≅ pullback (W.ι ≫ π) incl),
        e.hom ≫ pullback.snd _ _ = pullback.snd _ _ →
        Set.Finite {s : sectionsOf m |
          Set.range (sectionBC s generic ≫ e.hom ≫ pullback.fst _ _ ≫ W.ι) ⊆ good}

end OAI.NumberTheory.Vojta.Geometry
