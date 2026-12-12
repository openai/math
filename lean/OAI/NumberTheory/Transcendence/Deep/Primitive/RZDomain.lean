module

public import OAI.NumberTheory.Transcendence.Deep.RZ.Basic
public import OAI.NumberTheory.Transcendence.Geo.Point.LocalYoneda
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Domain of a field-valued point in a Riemann-Zariski space

Valuations admitting an extension to the specified scheme.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.RZ

variable {K : Type} [Field K] {X Y : Scheme.{0}} {A B : Type} [CommRing A] [CommRing B]

/-- Locus of valuations on which `x` extends. -/
def dom (x : X.pt K) : Set (RZ K) :=
  {v | ∃ y : X.pt v.ring, y.map v.ring.subtype = x}

lemma dom_pt_subset (f : X ⟶ Y) (x : X.pt K) : dom x ⊆ dom (f.pt x) := by
  rintro v ⟨y,rfl⟩
  exact ⟨f.pt y, (y.pt_map f _).symm⟩

lemma dom_sp (x : (Sp A).pt K) : dom x = over (Set.range x.toRingHom) := by
  ext v
  constructor
  · rintro ⟨y,rfl⟩ _ ⟨a,rfl⟩
    rw [Sp.toRingHom_map]
    exact (y.toRingHom a).2
  · intro h
    exact ⟨Sp.pt (x.toRingHom.codRestrict _ fun _ => h ⟨_,rfl⟩), by
      rw [Sp.pt_map]
      exact Sp.pt_toRingHom _⟩

lemma dom_cover (𝒰 : X.OpenCover) (x : X.pt K) :
    dom x = ⋃ i, ⋃ y : {y // (𝒰.f i).pt y = x}, dom y.val := by
  ext v
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨z,rfl⟩
    obtain ⟨i,y,rfl⟩ := 𝒰.exists_pt z
    exact ⟨i, ⟨_, Scheme.pt.pt_map ..⟩, y, rfl⟩
  · rintro ⟨i, ⟨y,rfl⟩, h⟩
    exact dom_pt_subset _ _ h

lemma isCompact_dom [CompactSpace X] (x : X.pt K) : IsCompact (dom x) := by
  let 𝒰 := X.affineCover.finiteSubcover
  rw [dom_cover 𝒰]
  refine isCompact_iUnion fun i => ?_
  have : Subsingleton {y // (𝒰.f i).pt y = x} :=
    ⟨fun a b => Subtype.ext ((𝒰.f i).pt_injective (a.prop.trans b.prop.symm))⟩
  refine isCompact_iUnion fun y => ?_
  have aux (A : CommRingCat) (z : (Sp A).pt K) : IsCompact (dom z) := by
    rw [dom_sp]
    exact isCompact_over _
  exact aux _ y.val

private lemma dom_ft_affine (f : Sp A ⟶ Sp B) [LocallyOfFiniteType f] (x : (Sp A).pt K) :
    ∃ U, IsOpen U ∧ dom x = dom (f.pt x) ∩ U := by
  let g := Sp.pre f
  let := g.toAlgebra
  have : LocallyOfFiniteType (Sp.map g) := by rw [Sp.map_pre]; infer_instance
  have : Algebra.FiniteType B A :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp this
  obtain ⟨s,hs⟩ := this.out
  refine ⟨over (x.toRingHom '' s), isOpen_over (s.finite_toSet.image _), Set.Subset.antisymm
    (Set.subset_inter (dom_pt_subset _ _) ?_) ?_⟩
  · rw [dom_sp]
    exact over_anti (Set.image_subset_range _ _)
  · rw [dom_sp, dom_sp]
    rintro v ⟨hv,hs'⟩ _ ⟨a,rfl⟩
    have hm : a ∈ Algebra.adjoin B (s : Set A) := hs.symm ▸ trivial
    induction hm using Algebra.adjoin_induction with
    | mem _ h => exact hs' ⟨_,h,rfl⟩
    | algebraMap r =>
      exact hv ⟨r, by rw [← Sp.map_pre f, Sp.map_pt, Sp.toRingHom_pt]; rfl⟩
    | add _ _ _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | mul _ _ _ _ ha hb => rw [map_mul]; exact mul_mem ha hb

lemma dom_ft (f : X ⟶ Sp B) [LocallyOfFiniteType f] (x : X.pt K) :
    ∃ U, IsOpen U ∧ dom x = dom (f.pt x) ∩ U := by
  let 𝒰 := X.affineCover
  have h (i) (y : {y // (𝒰.f i).pt y = x}) :
      ∃ U, IsOpen U ∧ dom y.val = dom (f.pt x) ∩ U := by
    rw [← congrArg f.pt y.prop, ← Scheme.pt.pt_comp]
    exact @dom_ft_affine _ _ _ _ _ _ _ (inferInstanceAs (LocallyOfFiniteType (𝒰.f i ≫ f))) _
  choose U hU e using h
  refine ⟨⋃ i, ⋃ y, U i y, isOpen_iUnion fun i => isOpen_iUnion (hU i), ?_⟩
  rw [dom_cover 𝒰]
  simp only [e, Set.inter_iUnion]

lemma of_specializes (x : X.pt K) (y : X) (h : x.support ⤳ y) :
    ∃ (v : RZ K) (z : X.pt v.ring), z.map v.ring.subtype = x ∧ z.support = y := by
  let sp : X.Os y →+* X.Os x.support := (X.presheaf.stalkSpecializes h).hom
  let f := x.evalOs.comp sp
  have e : (X.ptOs y).map sp = X.ptOs x.support :=
    Scheme.pt.ext (Scheme.SpecMap_stalkSpecializes_fromSpecStalk h)
  obtain ⟨v,hv,_⟩ := IsLocalRing.exists_factor_valuationRing f
  refine ⟨⟨v⟩, (X.ptOs y).map (f.codRestrict v.toSubring hv), ?_, ?_⟩
  · rw [Scheme.pt.map_map]
    change (X.ptOs y).map (x.evalOs.comp sp) = x
    rw [← Scheme.pt.map_map, e, x.ptOs_map_evalOs]
  · rw [Scheme.pt.support_map, Scheme.pt.support_ptOs]

lemma of_dominant (x : X.pt K) [IsDominant x.hom] (y : X) :
    ∃ (v : RZ K) (z : X.pt v.ring), z.map v.ring.subtype = x ∧ z.support = y :=
  of_specializes x y <| specializes_iff_mem_closure.mpr <|
    closure_mono (by rintro _ ⟨t,rfl⟩; exact congrArg x.hom (Subsingleton.elim _ _))
      (x.hom.denseRange y)

end OAI.NumberTheory.Transcendence.RZ
