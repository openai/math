module

public import OAI.NumberTheory.Vojta.Geometry.Birational.IsomorphismLocus
public import OAI.NumberTheory.Vojta.Geometry.Birational.Resolution
public import OAI.NumberTheory.Vojta.Geometry.Scheme.FunctionField
import Mathlib.AlgebraicGeometry.SpreadingOut
import OAI.NumberTheory.Transcendence.Geo.Point.Section

/-!
# Two checks on the meaning of resolution-related terminology

* For separated morphisms locally of finite type between integral schemes,
  `Birat` (defined by identifying dense opens) is equivalent to dominance
  plus isomorphism on function fields.
* Resolutions of a closed subvariety as used in Theorem B are independent of
  its presentation (closed immersion from an integral scheme with given image).
-/

public section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y : Scheme.{0}}

section

variable [IsIntegral X] [IsIntegral Y] {f : X ⟶ Y} [IsDominant f]

lemma Birat.bijective_mapFn (h : Birat f) : Function.Bijective f.mapFn := by
  refine ⟨f.mapFn.injective, fun x ↦ ?_⟩
  obtain ⟨U, i, _, _, _, _⟩ := h
  have : Nonempty U := i.denseRange.nonempty
  have := isIntegral_of_isOpenImmersion i
  obtain ⟨s, -, hs⟩ := U.exists_regAt (x := genericPoint U) (i.mapFn x)
  obtain ⟨t, rfl⟩ := (i ≫ f).rawMap_surjective s
  change U.atGen ((i ≫ f).rawMap t) = i.mapFn x at hs
  rw [Scheme.Hom.atGen_rawMap, Scheme.Hom.mapFn_comp] at hs
  exact ⟨Y.atGen t, i.mapFn.injective hs⟩

lemma birat_iff_bijective_mapFn [LocallyOfFiniteType f] [IsSeparated f] :
    Birat f ↔ Function.Bijective f.mapFn := by
  refine ⟨Birat.bijective_mapFn, fun h ↦ ?_⟩
  have : IsIso (Sp.map f.mapFn) := by
    have := (ConcreteCategory.isIso_iff_bijective (CommRingCat.ofHom f.mapFn)).mpr h
    change IsIso (Spec.map _)
    infer_instance
  let φ := inv (Sp.map f.mapFn) ≫ X.ptFn.hom
  have e : φ ≫ f = Y.ptFn.hom ≫ 𝟙 Y := by
    rw [Category.comp_id]
    unfold φ
    rw [Category.assoc, f.ptFn_comp, IsIso.inv_hom_id_assoc]
  obtain ⟨U, hu, g, e, e'⟩ := spread_out_of_isGermInjective' (𝟙 Y) f (x := genericPoint Y)
    φ e
  rw [Category.comp_id] at e'
  have := Opens.isDominant_ι (U.isOpen.dense ⟨_, hu⟩)
  have : IsDominant (U.fromSpecStalkOfMem _ hu ≫ g) := by
    rw [← e]; exact (inferInstance : IsDominant φ)
  have := IsDominant.of_comp (U.fromSpecStalkOfMem _ hu) g
  exact Birat.of_dominant_section e'

end

lemma presentation_iso {Y' : Scheme} {i : Y ⟶ X} {j : Y' ⟶ X}
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y']
    [IsClosedImmersion i] [IsClosedImmersion j] (h : Set.range i = Set.range j) :
    ∃ u : Y ⟶ Y', IsIso u ∧ u ≫ j = i := by
  obtain ⟨u, hu⟩ := IsClosedImmersion.exists_lift_of_reduced i j h.le
  obtain ⟨v, hv⟩ := IsClosedImmersion.exists_lift_of_reduced j i h.ge
  exact ⟨u, ⟨v, (cancel_mono i).mp (by rw [Category.assoc, hv, hu, Category.id_comp]),
    (cancel_mono j).mp (by rw [Category.assoc, hu, hv, Category.id_comp])⟩, hu⟩

lemma Resolves.transport {k : Type} [Field k] {π : X ⟶ Sp k} {D : Set X}
    {Y' V : Scheme} {i : Y ⟶ X} {j : Y' ⟶ X}
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y']
    [IsClosedImmersion i] [IsClosedImmersion j] (h : Set.range i = Set.range j)
    {f : V ⟶ Y} (hf : Resolves (i ≫ π) (i ⁻¹' D) f) :
    ∃ f' : V ⟶ Y', f' ≫ j = f ≫ i ∧ Resolves (j ≫ π) (j ⁻¹' D) f' := by
  obtain ⟨u, _, hu⟩ := presentation_iso h
  have e : (f ≫ u) ≫ j = f ≫ i := by rw [Category.assoc, hu]
  refine ⟨_, e, hf.integral, ?_, hf.birat.comp (.of_isIso _), ?_⟩
  · rw [← Category.assoc, e, Category.assoc]
    exact hf.projective
  · change SNC _ (((f ≫ u) ≫ j) ⁻¹' D)
    rw [← Category.assoc, e, Category.assoc]
    exact hf.snc

end OAI.NumberTheory.Vojta.Geometry
