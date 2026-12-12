module

public import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
public import OAI.NumberTheory.Vojta.Geometry.Marking.GenericInclusions
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import OAI.NumberTheory.Vojta.Geometry.Scheme.Image

/-! # Integrality lemmas for the marked projective closure

We use effective density (scheme-theoretic dominance under a qc hypothesis),
which pulls along flat morphisms.
-/

public section

open AlgebraicGeometry CategoryTheory Limits

namespace OAI.NumberTheory.Vojta.Geometry.Mark

variable {X Y Z : Scheme.{0}}

private lemma exists_dense_field (X : Scheme.{0}) [IsIntegral X] :
    ∃ (k : Type) (_ : Field k) (i : Sp k ⟶ X),
      IsSchemeTheoreticallyDominant i ∧ QuasiCompact i := by
  refine ⟨_, inferInstance, X.fromSpecStalk (genericPoint X), ?_, ?_⟩
  · have h : IsGenericInclusion (K := X.functionField)
        (X.fromSpecStalk (genericPoint X)) :=
      ⟨Iso.refl _, Category.id_comp _⟩
    have := h.isDominant
    exact .of_isDominant _
  · exact ⟨fun _ _ _ => (Set.toFinite _).isCompact⟩

lemma isIntegral_of_flatMono (f : X ⟶ Y) [Flat f] [Mono f] [QuasiCompact f]
    [IsIntegral Y] [Nonempty X] : IsIntegral X := by
  obtain ⟨k, _, i, _, _⟩ := exists_dense_field Y
  have : Nonempty ↥(pullback f i) := (pullback.fst f i).denseRange.nonempty
  have : Surjective (pullback.snd f i) := ⟨Function.surjective_to_subsingleton _⟩
  have := Flat.isIso_of_surjective_of_mono (pullback.snd f i)
  have := isIntegral_of_schemeDominant (inv (pullback.snd f i))
  exact isIntegral_of_schemeDominant (pullback.fst f i)

lemma isIntegral_of_flatGeomIntegral (f : X ⟶ Y) [Flat f] [GeometricallyIntegral f]
    [IsIntegral Y] : IsIntegral X := by
  obtain ⟨k, _, i, _, _⟩ := exists_dense_field Y
  have := GeometricallyIntegral.isIntegral_of_subsingleton (pullback.snd f i)
  exact isIntegral_of_schemeDominant (pullback.fst f i)

private lemma geomIntegral_precomp (f : X ⟶ Y) (g : Y ⟶ Z) [GeometricallyIntegral g]
    (h : ∀ {K : Type} [Field K] (z : Sp K ⟶ Z), [IsIntegral (pullback g z)] →
        IsIntegral (pullback f (pullback.fst g z))) : GeometricallyIntegral (f ≫ g) := by
  constructor
  intro K _ z P fst snd hp
  have := GeometricallyIntegral.isIntegral_of_subsingleton (pullback.snd g z)
  have := h z
  have hp' := (IsPullback.of_hasPullback f _).paste_vert (IsPullback.of_hasPullback g z)
  exact isIntegral_of_schemeDominant (hp'.isoPullback ≪≫ hp.isoPullback.symm).hom

lemma geomIntegral_comp (f : X ⟶ Y) (g : Y ⟶ Z) [Flat f] [GeometricallyIntegral f]
    [GeometricallyIntegral g] : GeometricallyIntegral (f ≫ g) :=
  geomIntegral_precomp f g (fun _ _ =>
    isIntegral_of_flatGeomIntegral (pullback.snd _ _))

lemma geomIntegral_precomp_flatMono_singleton (f : X ⟶ Y) (g : Y ⟶ Z)
    [Flat f] [Mono f] [QuasiCompact f] [GeometricallyIntegral g]
    [Nonempty X] [Subsingleton Z] : GeometricallyIntegral (f ≫ g) := by
  apply geomIntegral_precomp
  intro K _ z _
  have : Surjective z := ⟨Function.surjective_to_subsingleton _⟩
  have := (pullback.fst f (pullback.fst g z)).surjective.nonempty
  exact isIntegral_of_flatMono (pullback.snd _ _)

end OAI.NumberTheory.Vojta.Geometry.Mark

namespace OAI.NumberTheory.Vojta.Geometry.IsGenericInclusion

lemma geomIntegral_comp {K : Type} [Field K] {C S : Scheme.{0}} [IsIntegral C]
    {i : Sp K ⟶ C} (hi : IsGenericInclusion i) (g : C ⟶ S)
    [GeometricallyIntegral g] [Subsingleton S] :
    GeometricallyIntegral (i ≫ g) := by
  have := hi.isPreimmersion
  have := hi.flat
  have : QuasiCompact i := ⟨fun _ _ _ => (Set.toFinite _).isCompact⟩
  exact Mark.geomIntegral_precomp_flatMono_singleton i g

end OAI.NumberTheory.Vojta.Geometry.IsGenericInclusion

namespace OAI.NumberTheory.Vojta.Geometry.Mark

/-! ## Closure -/

lemma projective_model {T X S : Scheme.{0}} (u : S ⟶ T) [Mono u] [Flat u]
    [QuasiCompact u] (f : X ⟶ S) [IsProjective f] :
    ∃ (Y : Scheme) (q : Y ⟶ T) (d : X ⟶ Y), IsProjective q ∧
      IsPullback d f q u ∧ IsSchemeTheoreticallyDominant d := by
  obtain ⟨ι, _, g, h⟩ := IsProjective.embedding (f := f)
  let P := T ⨯ PSpace ι
  let b : X ⟶ P := prod.lift (f ≫ u) g
  let a : P ⟶ T := prod.fst
  have e : b ≫ a = f ≫ u := prod.lift_fst ..
  have := IsProjective.isProper f
  have : QuasiCompact (b ≫ a) := by rw [e]; infer_instance
  have := QuasiCompact.of_comp b a
  refine ⟨_, b.imageι ≫ a, b.toImage, ?_, b.isPullback_toImage_of_lift_closed _ _ _ e ?_,
    inferInstance⟩
  · have := IsProjective.of_isClosedImmersion b.imageι
    infer_instance
  · exact IsClosedImmersion.of_comp_sep _
      (prod.lift (pullback.snd a u) (pullback.fst a u ≫ prod.snd)) _ _
      (prod.lift_fst ..) (by
        simpa [b, pullback.lift_fst_assoc, pullback.lift_snd, prod.lift_snd] using h)

lemma geom_model {k K : Type} [Field k] [Field K]
    {C X : Scheme.{0}} [IsIntegral C] (c : C ⟶ Sp k) [GeometricallyIntegral c]
    {i : Sp K ⟶ C} (hi : IsGenericInclusion i)
    (x : X ⟶ Sp K) [GeometricallyIntegral x] [IsProjective x]
    {D : Set X} (hD : IsClosed D) :
    ∃ (Z : Scheme.{0}) (π : Z ⟶ C) (j : X ⟶ Z) (F : Set Z),
      IsProjective π ∧ GeometricallyIntegral (π ≫ c) ∧ IsDominant j ∧
      IsPullback j x π i ∧ IsClosed F ∧ j ⁻¹' F = D := by
  have := hi.isPreimmersion
  have := hi.flat
  have : QuasiCompact i := ⟨fun _ _ _ => (Set.toFinite _).isCompact⟩
  obtain ⟨Z, π, j, hp, sq, hd⟩ := projective_model i x
  have : QuasiCompact j := MorphismProperty.of_isPullback sq.flip inferInstance
  refine ⟨Z, π, j, closure (j '' D), hp, ?_, inferInstance, sq, isClosed_closure, ?_⟩
  · have := hi.geomIntegral_comp c
    apply geomIntegral_of_schemeDominant j
    rw [← Category.assoc, sq.w, Category.assoc]
    exact geomIntegral_comp x (i ≫ c)
  · have : IsPreimmersion j := MorphismProperty.of_isPullback sq.flip inferInstance
    exact (j.isEmbedding.closure_eq_preimage_closure_image D).symm.trans hD.closure_eq

end OAI.NumberTheory.Vojta.Geometry.Mark
