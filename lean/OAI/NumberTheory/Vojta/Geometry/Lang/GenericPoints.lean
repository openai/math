module

public import OAI.NumberTheory.Vojta.Geometry.Lang.IntegralSections
import OAI.NumberTheory.Vojta.Geometry.Scheme.GeometricIntegrality
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-!
# Two standard identifications (Theorem C)

* Points with range in an open subscheme = points of that open subscheme.
* Geometric integrality can equivalently be read as integrality
  after base change just to the algebraic closure.
-/

open AlgebraicGeometry CategoryTheory Limits

namespace OAI.NumberTheory.Vojta.Geometry.Lang

/-- The range condition on a point in Theorem C simply says it lies in U.
Here `i` plays the role of the field extension K'/K. -/
public lemma points_open {S T X : Scheme.{0}} (π : X ⟶ S) (U : X.Opens)
    (i : T ⟶ S) :
    Set.BijOn (· ≫ U.ι)
      {x : T ⟶ U.toScheme | x ≫ U.ι ≫ π = i}
      {x : T ⟶ X | x ≫ π = i ∧ Set.range x ⊆ U} := by
  refine ⟨?_, fun _ _ _ _ => (cancel_mono U.ι).mp, ?_⟩
  · intro x hx
    refine ⟨(Category.assoc ..).trans hx, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact (x z).property
  · rintro x ⟨hx, hu⟩
    have h : Set.range x ⊆ Set.range U.ι := U.range_ι.symm ▸ hu
    exact ⟨_, by simp [hx], IsOpenImmersion.lift_fac U.ι x h⟩

/-- The morphism occurring in the range condition for sections of `m` is
indeed a point over `i`. Combining with `points_open`, that range condition
is precisely that this point lies in U. The morphism is formed by
first taking the point of M_{K'} by base change of the section,
applying the given identification, projecting from (X ∖ D)_{K'} to
X ∖ D, then composing into X. -/
public lemma generic_is_point {S T X A M : Scheme.{0}} (π : X ⟶ S) (W : X.Opens)
    (i : T ⟶ S) (m : M ⟶ A) (generic : T ⟶ A)
    (e : pullback m generic ≅ pullback (W.ι ≫ π) i)
    (he : e.hom ≫ pullback.snd _ _ = pullback.snd _ _) (s : sectionsOf m) :
    (sectionBC s generic ≫ e.hom ≫ pullback.fst _ _ ≫ W.ι) ≫ π = i := by
  rw [Category.assoc, Category.assoc, Category.assoc, pullback.condition,
    ← Category.assoc e.hom, he]
  exact (pullback.lift_snd_assoc ..).trans (Category.id_comp _)

variable {k K L : Type} [Field k] [Field K] [Field L]

private lemma common (i : Sp K ⟶ Sp k) (j : Sp L ⟶ Sp k) :
    ∃ (F : Type) (_ : Field F) (a : Sp F ⟶ Sp K) (b : Sp F ⟶ Sp L),
      a ≫ i = b ≫ j := by
  have : Surjective j := ⟨Function.surjective_to_subsingleton _⟩
  obtain ⟨x, -⟩ := (pullback.fst i j).surjective (Classical.arbitrary _)
  let p := (pullback i j).fromSpecResidueField x
  exact ⟨(pullback i j).residueField x, inferInstance, p ≫ pullback.fst _ _,
    p ≫ pullback.snd _ _, by rw [Category.assoc, Category.assoc, pullback.condition]⟩

private lemma geom_reflect {X : Scheme.{0}} (π : X ⟶ Sp k) (i : Sp K ⟶ Sp k)
    [GeometricallyIntegral (pullback.snd π i)] :
    GeometricallyIntegral π := by
  constructor
  intro L _ j Y x y hp
  obtain ⟨F, _, a, b, e⟩ := common i j
  let r := pullback.fst y b ≫ x
  let s := pullback.snd y b
  have outer : IsPullback r s π (a ≫ i) :=
    e.symm ▸ (IsPullback.of_hasPullback y b).paste_horiz hp
  let z := pullback.lift r (s ≫ a)
    (f := π) (g := i) (by rw [Category.assoc]; exact outer.w)
  have top : IsPullback z s (pullback.snd π i) a :=
    .of_right (by unfold z; rw [pullback.lift_fst]; exact outer)
      (pullback.lift_snd ..) (.of_hasPullback ..)
  have : IsIntegral (pullback y b) :=
    GeometricallyIntegral.geometrically_isIntegral _ _ _ top
  have : Surjective b := ⟨Function.surjective_to_subsingleton _⟩
  have : IsSchemeTheoreticallyDominant b := .of_isDominant _
  rw [isIntegral_iff_irreducibleSpace_and_isReduced]
  exact ⟨(pullback.fst y b).surjective.irreducibleSpace (pullback.fst y b).continuous,
    IsSchemeTheoreticallyDominant.isReduced (pullback.fst y b)⟩

/-- Geometric integrality tested after base change to the algebraic closure. -/
public lemma geom_test {X : Scheme.{0}} [CharZero k] (π : X ⟶ Sp k) :
    GeometricallyIntegral π ↔ IsIntegral (geom π) := by
  constructor
  · intro _
    exact GeometricallyIntegral.geometrically_isIntegral _ _ _
      (IsPullback.of_hasPullback ..)
  · intro h
    have := geom_integral_of_closed (geomπ π)
    exact geom_reflect π (geomBase k)

end OAI.NumberTheory.Vojta.Geometry.Lang
