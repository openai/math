module

public import OAI.NumberTheory.Vojta.Geometry.Birational.IsomorphismLocus
public import OAI.NumberTheory.Vojta.Geometry.Birational.Existence
public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.SimpleCrossings
import OAI.NumberTheory.Vojta.Geometry.Scheme.Image
import OAI.NumberTheory.Vojta.Geometry.Scheme.GeometricIntegrality

/-!
# Behavior of resolutions

* `Resolves.geomIntegral`, `Resolves.baseChange`.
* `exists_resolves_lift`: given an arrow into the target of a proper morphism,
  hitting its isomorphism locus, it lifts after resolving the domain.
* `Resolves.common`: common resolution.
-/

public section

open AlgebraicGeometry CategoryTheory Limits

namespace OAI.NumberTheory.Vojta.Geometry

variable {k K : Type} [Field k] [Field K] {X Y X' Y' : Scheme.{0}}

lemma geom_integral_of_open (π : X ⟶ Sp k) [GeometricallyIntegral π]
    (f : Y ⟶ X) [IsOpenImmersion f] [Nonempty Y] :
    GeometricallyIntegral (f ≫ π) := by
  constructor
  intro L _ s Z i p h
  have : IsIntegral (pullback π s) :=
    GeometricallyIntegral.geometrically_isIntegral _ _ _ (.of_hasPullback _ _)
  obtain ⟨g, h₁, h₂⟩ := (IsPullback.of_hasPullback π s).exists_lift (i ≫ f) p
    ((Category.assoc _ _ _).trans h.w)
  have : IsOpenImmersion g := MorphismProperty.of_isPullback
    (.of_bot (by rwa [h₂]) h₁.symm (.of_hasPullback _ _)) inferInstance
  have : Surjective i := MorphismProperty.of_isPullback h.flip inferInstance
  have : Nonempty Z := i.surjective.nonempty
  exact isIntegral_of_isOpenImmersion g

lemma Birat.geomIntegral (π : X ⟶ Sp k) [GeometricallyIntegral π]
    [AlgebraicGeometry.IsReduced Y] [IsLocallyNoetherian Y] {f : Y ⟶ X}
    (h : Birat f) : GeometricallyIntegral (f ≫ π) := by
  have := GeometricallyIntegral.isIntegral_of_subsingleton π
  obtain ⟨U, i, _, _, _, _⟩ := h
  have : Nonempty U := (i ≫ f).denseRange.nonempty
  apply geom_integral_of_dominant _ i
  rw [← Category.assoc]
  exact geom_integral_of_open _ _

namespace Resolves

variable {π : X ⟶ Sp k} {D : Set X} {f : Y ⟶ X} (h : Resolves π D f)
include h

lemma proper_comp : IsProper (f ≫ π) :=
  have := h.projective
  IsProjective.isProper _

lemma projective_map [IsSeparated π] : IsProjective f :=
  have := h.projective
  .of_comp f π

lemma proper [IsSeparated π] : IsProper f :=
  have := h.projective_map
  IsProjective.isProper _

lemma geomIntegral [GeometricallyIntegral π] : GeometricallyIntegral (f ≫ π) :=
  have := h.integral
  have := h.proper_comp
  have := LocallyOfFiniteType.isLocallyNoetherian (f ≫ π)
  h.birat.geomIntegral _

lemma baseChange [GeometricallyIntegral π]
    {i : Sp K ⟶ Sp k} {π' : X' ⟶ Sp K} {p : X' ⟶ X} {f' : Y' ⟶ X'} {q : Y' ⟶ Y}
    (h₁ : IsPullback p π' π i) (h₂ : IsPullback q f' f p) :
    Resolves π' (p ⁻¹' D) f' := by
  have := h.integral
  have := GeometricallyIntegral.isIntegral_of_subsingleton π
  have := h.geomIntegral
  have : Flat p := MorphismProperty.of_isPullback h₁.flip inferInstance
  have h₃ := h₂.paste_vert h₁
  refine ⟨GeometricallyIntegral.geometrically_isIntegral _ _ _ h₃,
    MorphismProperty.of_isPullback h₃ h.projective, h.birat.baseChange h₂, ?_⟩
  change SNC _ ((f' ≫ p) ⁻¹' D)
  rw [← h₂.w]
  change SNC _ (q ⁻¹' (f ⁻¹' D))
  exact h.snc.baseChange h₃

end Resolves

lemma exists_birat_lift (a : X' ⟶ X) [IsProper a]
    (f : Y ⟶ X) [IsIntegral Y] [IsLocallyNoetherian Y]
    (h : ∃ y, f y ∈ isoLocus a) :
    ∃ (Y' : Scheme) (b : Y' ⟶ Y) (g : Y' ⟶ X'),
      IsIntegral Y' ∧ IsProper b ∧ Birat b ∧ g ≫ a = b ≫ f := by
  -- Over U we can lift f to X'; take the closure of the graph.
  let U := f ⁻¹ᵁ isoLocus a
  have : Nonempty (U : Scheme) := Set.Nonempty.to_subtype h
  obtain ⟨k, hk, -⟩ := existsUnique_lift_of_range_subset_isoLocus (f := a) (U.ι ≫ f)
    (by rintro _ ⟨y, rfl⟩; exact y.2)
  obtain ⟨j, hj, -⟩ := (IsPullback.of_hasPullback f a).exists_lift _ _ hk.symm
  have := Opens.isDominant_ι (U.isOpen.dense h)
  have : QuasiCompact (j ≫ pullback.fst f a) := by rw [hj]; infer_instance
  have : QuasiCompact j := .of_comp j (pullback.fst f a)
  have := isIntegral_of_isOpenImmersion U.ι
  have := isIntegral_image j
  refine ⟨_, j.imageι ≫ pullback.fst _ _, j.imageι ≫ pullback.snd _ _,
    inferInstance, inferInstance, ?_, by rw [Category.assoc, Category.assoc, pullback.condition]⟩
  exact Birat.of_dominant_section (i := j.toImage) (j := U.ι) (by simpa)

lemma exists_resolves_lift [CharZero k] (a : X' ⟶ X) [IsProper a]
    (f : Y ⟶ X) (π : Y ⟶ Sp k) [IsIntegral Y] [IsProper π]
    {D : Set Y} (hD : IsClosed D) (hD' : D ≠ Set.univ)
    (h : ∃ y, f y ∈ isoLocus a) :
    ∃ (Y' : Scheme) (b : Y' ⟶ Y) (g : Y' ⟶ X'),
      Resolves π D b ∧ g ≫ a = b ≫ f := by
  have := LocallyOfFiniteType.isLocallyNoetherian π
  obtain ⟨Z, b, g, _, _, hb, e⟩ := exists_birat_lift a f h
  have := hb.surjective
  obtain ⟨Y', p, hp⟩ := exists_resolves (b ≫ π) (hD.preimage b.continuous)
    (fun e ↦ hD' (b.surjective.preimage_injective e))
  refine ⟨_, p ≫ b, p ≫ g, ⟨hp.integral, ?_, hp.birat.comp hb, ?_⟩, ?_⟩
  · rw [Category.assoc]
    exact hp.projective
  · rw [Category.assoc]
    exact hp.snc
  · rw [Category.assoc, Category.assoc, e]

/-- Common resolution by resolving the closure of the graph. -/
lemma Resolves.common [CharZero k] {π : X ⟶ Sp k} [IsSeparated π]
    {D : Set X} {a : Y ⟶ X} {a' : Y' ⟶ X}
    (ha : Resolves π D a) (ha' : Resolves π D a') :
    ∃ (Z : Scheme) (b : Z ⟶ Y) (b' : Z ⟶ Y'),
      Resolves (a ≫ π) (a ⁻¹' D) b ∧ Resolves (a' ≫ π) (a' ⁻¹' D) b' ∧
      b ≫ a = b' ≫ a' := by
  have := ha.integral
  have := ha'.integral
  have := ha.proper_comp
  have := ha.birat.isDominant
  have := ha'.proper
  have : Nonempty X := Nonempty.map a inferInstance
  obtain ⟨Z, b, b', hb, e⟩ := exists_resolves_lift a' a (a ≫ π) ha.snc.isClosed
    (Set.nonempty_compl.mp ha.snc.dense_compl.nonempty)
    (a.denseRange.exists_mem_open (isoLocus a').isOpen ha'.birat.dense_isoLocus.nonempty)
  refine ⟨Z, b, b', hb, ⟨hb.integral, ?_, ?_, ?_⟩, e.symm⟩
  · rw [← Category.assoc, e, Category.assoc]
    exact hb.projective
  · apply ha'.birat.cancel_right
    rw [e]
    exact hb.birat.comp ha.birat
  · change SNC _ ((b' ≫ a') ⁻¹' D)
    rw [← Category.assoc, e, Category.assoc]
    exact hb.snc

end OAI.NumberTheory.Vojta.Geometry
