module

public import Mathlib.AlgebraicGeometry.FunctionField
public import OAI.NumberTheory.Transcendence.Geo.Point.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
import OAI.NumberTheory.Transcendence.Geo.Point.LocalYoneda

/-! # Generic inclusion

Interface for identifying an integral scheme's function field with a given field.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Limits

namespace OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K] {C : Scheme.{0}} [IsIntegral C]

/-- Inclusion of the generic point (including its full residue field). -/
def IsGenericInclusion (i : Sp K ⟶ C) : Prop :=
  ∃ e : Sp K ≅ Spec C.functionField, e.hom ≫ C.fromSpecStalk (genericPoint C) = i

namespace IsGenericInclusion

variable {i : Sp K ⟶ C}

lemma isPreimmersion (h : IsGenericInclusion i) : IsPreimmersion i := by
  obtain ⟨e, rfl⟩ := h
  infer_instance

lemma flat (h : IsGenericInclusion i) : Flat i := by
  obtain ⟨e, rfl⟩ := h
  infer_instance

private lemma singleton :
    Subsingleton (Spec C.functionField) :=
  inferInstanceAs (Subsingleton (Sp C.functionField))

lemma apply_eq (h : IsGenericInclusion i) (x : Sp K) : i x = genericPoint C := by
  obtain ⟨e, rfl⟩ := h
  have := singleton (C := C)
  rw [Scheme.Hom.comp_apply,
      show e.hom x = IsLocalRing.closedPoint _ from Subsingleton.elim ..,
      Scheme.fromSpecStalk_closedPoint]

lemma range_eq (h : IsGenericInclusion i) : Set.range i = {genericPoint C} := by
  ext x
  simp [h.apply_eq, eq_comm]

lemma isDominant (h : IsGenericInclusion i) : IsDominant i := by
  refine ⟨?_⟩
  unfold DenseRange
  rw [h.range_eq]
  exact dense_iff_closure_eq.mpr (genericPoint_spec _)

lemma _root_.OAI.NumberTheory.Vojta.Geometry.exists_lift_flat_mono {X Y Z : Scheme.{0}} (f : X ⟶ Y)
    [Flat f] [QuasiCompact f] [Mono f] (g : Z ⟶ Y)
    (h : Set.range g ⊆ Set.range f) : ∃ e, e ≫ f = g := by
  have : Surjective (pullback.fst g f) := by
    constructor
    rw [← Set.range_eq_univ, Scheme.Pullback.range_fst]
    exact Set.preimage_eq_univ_iff.mpr h
  have := Flat.isIso_of_surjective_of_mono (pullback.fst g f)
  exact ⟨inv (pullback.fst g f) ≫ pullback.snd g f,
    by rw [Category.assoc, ← pullback.condition, IsIso.inv_hom_id_assoc]⟩

lemma of_isDominant (i : Sp K ⟶ C) [IsDominant i] [Mono i] : IsGenericInclusion i := by
  let f : Spec C.functionField ⟶ C := C.fromSpecStalk (genericPoint C)
  have := singleton (C := C)
  have : AlgebraicGeometry.IsIntegral (Spec C.functionField) :=
    inferInstanceAs (AlgebraicGeometry.IsIntegral (Sp C.functionField))
  have : QuasiCompact f := ⟨fun s _ _ => (Set.toFinite _).isCompact⟩
  obtain ⟨e, he⟩ := exists_lift_flat_mono f i (by
    rintro _ ⟨x, rfl⟩
    have : i x = genericPoint C := by
      apply ((genericPoint_spec _).eq _).symm
      rw [IsGenericPoint,
        show ({i x} : Set C) = Set.range i by
          ext
          simp [eq_comm, Subsingleton.elim (α := Sp K) _ x]]
      exact i.denseRange.closure_range
    rw [this]
    exact ⟨_, Scheme.fromSpecStalk_closedPoint ..⟩)
  have : Mono e := mono_of_mono_fac he
  have : Surjective e := ⟨Function.surjective_to_subsingleton _⟩
  have := Flat.isIso_of_surjective_of_mono e
  exact ⟨asIso e, he⟩

end IsGenericInclusion

end OAI.NumberTheory.Vojta.Geometry
