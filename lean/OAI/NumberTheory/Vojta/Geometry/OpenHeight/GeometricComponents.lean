module

public import OAI.NumberTheory.Vojta.Geometry.LineBundle.Positivity
public import OAI.NumberTheory.Vojta.Geometry.Scheme.Image
public import OAI.NumberTheory.Vojta.Geometry.Birational.Morphism
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import OAI.NumberTheory.Transcendence.Geo.Proj.AmpleClopen
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth

/-!
# Geometric components in the proof of Theorem B

We apply the definition of τ to a geometric component of a log resolution over K.
-/

public section
noncomputable section
open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.Geometry.OpenHeight
variable {K L : Type} [Field K] [Field L]
variable {X X' V V' : Scheme.{0}}

/-- After extension to an algebraic closure, there is a component mapping onto V. -/
theorem exists_component
    [IrreducibleSpace V] (π : V' ⟶ Sp L) [Smooth π]
    (q : V' ⟶ V) [Surjective q] [UniversallyClosed q] :
    ∃ U : V'.Opens, IsClosedImmersion U.ι ∧ Surjective (U.ι ≫ q) ∧ IsIntegral U := by
  obtain ⟨x, hx⟩ := q.surjective (genericPoint V)
  have h := π.isClopen_component_of_smooth (irreducibleComponent_mem_irreducibleComponents x)
  let U : V'.Opens := ⟨_, h.isOpen⟩
  have : IsClosedImmersion U.ι := .of_isPreimmersion _ (U.range_ι.symm ▸ h.isClosed)
  refine ⟨U, this, ⟨?_⟩, ?_⟩
  · have e := (genericPoint_spec V).mem_closed_set_iff (U.ι ≫ q).isClosedMap.isClosed_range
    obtain ⟨y, hy⟩ : x ∈ Set.range U.ι := U.range_ι.symm ▸ mem_irreducibleComponent
    exact fun v => e.mp ⟨y, (congrArg q hy).trans hx⟩ (Set.mem_univ v)
  · have : IrreducibleSpace U :=
      isIrreducible_iff_irreducibleSpace.mp isIrreducible_irreducibleComponent
    exact (U.ι ≫ π).isIntegral_of_smooth

theorem exists_component_geom
    [IrreducibleSpace V] {π : V ⟶ Sp K} [Smooth π] {π' : V' ⟶ Sp L}
    {q : V' ⟶ V} [Algebra K L] [Algebra.IsAlgebraic K L]
    (h : IsPullback q π' π (Sp.map (algebraMap K L))) :
    ∃ U : V'.Opens, IsClosedImmersion U.ι ∧ Surjective (U.ι ≫ q) ∧ IsIntegral U := by
  have : IsIntegralHom (Sp.map (algebraMap K L)) :=
    IsIntegralHom.SpecMap_iff.mpr fun _ => Algebra.IsIntegral.isIntegral _
  have := MorphismProperty.of_isPullback (P := @Surjective) h.flip inferInstance
  have := MorphismProperty.of_isPullback (P := @UniversallyClosed) h.flip inferInstance
  have := MorphismProperty.of_isPullback (P := @Smooth) h inferInstance
  exact exists_component π' q

open CategoryTheory.Limits

theorem _root_.OAI.NumberTheory.Vojta.Geometry.birat_toImage
    {U : Scheme.{0}} (f : V ⟶ X) (j : U ⟶ V)
    [IsIntegral V] [QuasiCompact f] [IsOpenImmersion j] [IsDominant j] [QuasiCompact j]
    [IsImmersion (j ≫ f)] : Birat f.toImage := by
  have := isIntegral_image f
  have : IsImmersion (j ≫ f.toImage) := by
    apply (IsImmersion.comp_iff _ f.imageι).mp
    rw [Category.assoc, Scheme.Hom.toImage_imageι]
    infer_instance
  exact ⟨U, j, inferInstance, inferInstance, isOpenImmersion_of_isDominant _, inferInstance⟩

/-- Birationality onto the image survives restriction of a base-changed morphism
to a geometric component dominating V. -/
theorem birat_component_toImage
    {Y C : Scheme.{0}} {f : V ⟶ Y} {i : Y ⟶ X}
    {q : V' ⟶ V} {qX : X' ⟶ X} {f' : V' ⟶ X'} (h : IsPullback q f' (f ≫ i) qX)
    (hf : Birat f) [IsClosedImmersion i] [Nonempty V] [IsLocallyNoetherian V]
    (c : C ⟶ V') [IsClosedImmersion c] [Surjective (c ≫ q)] [IsIntegral C]
    [QuasiCompact f'] : Birat (c ≫ f').toImage := by
  obtain ⟨U, j, _, _, _, _⟩ := hf
  have : IsImmersion (j ≫ f ≫ i) := by rw [← Category.assoc]; infer_instance
  have h' := IsPullback.of_hasPullback j q
  have := MorphismProperty.of_isPullback (P := @IsImmersion) (h'.paste_vert h) inferInstance
  let j' := pullback.snd j q
  have : IsImmersion (pullback.snd j' c ≫ c ≫ f') := by
    rw [← pullback.condition_assoc]; infer_instance
  have h'' := (IsPullback.of_hasPullback j' c).paste_horiz h'
  have := MorphismProperty.of_isPullback (P := @Surjective) h''.flip inferInstance
  have : Nonempty U := j.denseRange.nonempty
  have := (pullback.fst j' c ≫ pullback.fst j q).denseRange.nonempty
  have : IsDominant (pullback.snd j' c) :=
    ⟨(pullback.snd j' c).isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  exact birat_toImage _ (pullback.snd j' c)

open OAI.NumberTheory.Transcendence.LineBundle

theorem eff_of_component
    (c : X ⟶ V) [IsOpenImmersion c] [IsClosedImmersion c] (A : V.Line)
    (h : Eff (c.lineMap A)) : Eff A := by
  obtain ⟨s, hs, x, hx⟩ := h
  obtain ⟨s', hs', rfl⟩ := exists_of_reg_pull c hs
  obtain ⟨t, ht, e, _⟩ := RegOn.extend_clopen (U := c.opensRange) hs' c.isClosedMap.isClosed_range
  exact ⟨t, ht, c x, by rw [e (c x) ⟨x, rfl⟩, ← c.isUnit_rawMap]; exact hx⟩

theorem qEff_of_component
    (c : X ⟶ V) [IsOpenImmersion c] [IsClosedImmersion c] (A : V.Line)
    (h : QEff (c.lineMap A)) : QEff A := by
  obtain ⟨n, hn, h⟩ := h
  exact ⟨n, hn, eff_of_component c _ (by rwa [map_pow])⟩

end OAI.NumberTheory.Vojta.Geometry.OpenHeight
