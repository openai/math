module

public import OAI.NumberTheory.Transcendence.Geo.Ideal.AffineSpace
public import OAI.NumberTheory.Transcendence.Geo.Blowup.Construction

/-! # Blowing up coordinate subspaces

We give explicit charts for blowing up a coordinate ideal in affine space.
The chart indexed by `i` in a set of coordinates `C` is again affine space,
mapping down by `AffineSpace.blow S C i`. The exceptional pulls back
to the `i`th coordinate ideal.

* `AffineSpace.blowCoords`: monomial substitution
* `IsBlowup.affineSpaceChart`: the open immersion
-/

@[expose] public section
noncomputable section

open CategoryTheory
open scoped nonZeroDivisors
open OAI.NumberTheory.Transcendence.TerminalAtlas

namespace AlgebraicGeometry

open Scheme IdealSheafData

universe u
variable {S X : Scheme.{u}} {n : Type u}

namespace AffineSpace

section algebra

variable {ι R A : Type*} [CommRing R] [CommRing A] (C : Set ι) (i : ι)

open scoped Classical in
/-- The `i`th blowup substitution for the tuple `z`. -/
def blowCoords (z : ι → R) (j : ι) : R :=
  if j ∈ C ∧ j ≠ i then z i * z j else z j

lemma blowCoords_mem (z : ι → R) {j : ι} (hj : j ∈ C) (hne : j ≠ i) :
    blowCoords C i z j = z i * z j := ite_eq_left ⟨hj,hne⟩

lemma blowCoords_notMem (z : ι → R) {j : ι} (hj : j ∉ C) :
    blowCoords C i z j = z j := ite_eq_right (fun h ↦ hj h.1)

@[simp]
lemma blowCoords_self (z : ι → R) : blowCoords C i z i = z i :=
  ite_eq_right (fun h ↦ h.2 rfl)

lemma map_blowCoords (φ : R →+* A) (z : ι → R) (j : ι) :
    φ (blowCoords C i z j) = blowCoords C i (φ ∘ z) j := by
  unfold blowCoords
  split
  · exact map_mul ..
  · rfl

lemma span_blowCoords {i : ι} (hi : i ∈ C) (z : ι → R) :
    Ideal.span (Set.range fun j : C ↦ blowCoords C i z j.val) = Ideal.span {z i} := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨⟨j,hj⟩,rfl⟩
    change blowCoords _ _ _ j ∈ Ideal.span _
    rw [Ideal.mem_span_singleton]
    rcases eq_or_ne j i with rfl | hne
    · rw [blowCoords_self]
    · rw [blowCoords_mem _ _ _ hj hne]
      exact dvd_mul_right ..
  · exact Ideal.span_mono (Set.singleton_subset_iff.mpr ⟨⟨i,hi⟩,blowCoords_self ..⟩)

lemma exists_blowCoords (w : ι → R) (hw : ∀ j ∈ C, w i ∣ w j) :
    ∃ z, blowCoords C i z = w := by
  classical
  choose t ht using hw
  let z j := if h : j ∈ C ∧ j ≠ i then t j h.1 else w j
  have e : z i = w i := dite_eq_right (fun h ↦ h.2 rfl)
  refine ⟨z,funext fun j ↦ ?_⟩
  unfold blowCoords
  split
  · next hj => rw [e, show z j = _ from dite_eq_left hj]; exact (ht _ _).symm
  · exact dite_eq_right ‹_›

lemma blowCoords_unique {w z z' : ι → R} (hw : w i ∈ R⁰)
    (h : blowCoords C i z = w) (h' : blowCoords C i z' = w) :
    z = z' := by
  have ei : z i = w i := by rw [← h, blowCoords_self]
  have ei' : z' i = w i := by rw [← h', blowCoords_self]
  funext j
  have e := congrFun (h.trans h'.symm) j
  unfold blowCoords at e
  split at e
  · rw [ei, ei'] at e
    exact (mul_cancel_left_mem_nonZeroDivisors hw).mp e
  · exact e

end algebra

variable (S) (C : Set n) (i : n)

/-- Standard chart projection. -/
def blow : 𝔸(n; S) ⟶ 𝔸(n; S) :=
  homOfVector (𝔸(n; S) ↘ S) (blowCoords C i (coord S))

@[reassoc (attr := simp)]
lemma blow_over : blow S C i ≫ 𝔸(n; S) ↘ S = 𝔸(n; S) ↘ S :=
  homOfVector_over ..

@[simp]
lemma blow_appTop_coord (j : n) :
    (blow S C i).appTop (coord S j) = blowCoords C i (coord S) j :=
  homOfVector_appTop_coord ..

@[simp]
lemma blow_rawMap (j : n) :
    (blow S C i).rawMap (raw S j) = blowCoords C i (raw S) j := by
  funext x
  rw [rawMap_apply, blow_appTop_coord]
  unfold blowCoords
  split
  · rw [Pi.mul_apply, map_mul, raw_apply, raw_apply]
  · rw [raw_apply]

lemma blow_rawMap_apply (j : n) (x : 𝔸(n; S)) :
    (blow S C i).rawMap (raw S j) x = blowCoords C i (fun k ↦ raw S k x) j := by
  rw [blow_rawMap]
  unfold blowCoords
  split <;> rfl

lemma ptCoord_pt_blow {A : Type u} [CommRing A] (a : 𝔸(n; S).pt A) :
    ptCoord ((blow S C i).pt a) = blowCoords C i (ptCoord a) := by
  funext j
  apply Sp.raw_injective
  rw [raw_ptCoord, pt.hom_pt, Hom.comp_rawMap, RingHom.comp_apply, blow_rawMap,
    map_blowCoords, map_blowCoords]
  congr 1
  exact funext fun _ ↦ (raw_ptCoord ..).symm

lemma comp_blow_appTop_coord (g : X ⟶ 𝔸(n; S)) (j : n) :
    (g ≫ blow S C i).appTop (coord S j) =
      blowCoords C i (fun k ↦ g.appTop (coord S k)) j := by
  rw [Hom.comp_appTop, ConcreteCategory.comp_apply, blow_appTop_coord]
  exact map_blowCoords _ _ g.appTop.hom _ _

lemma comap_blow_coordIdeal : (coordIdeal S i).comap (blow S C i) = coordIdeal S i :=
  ext_stalk fun _ ↦ by
    rw [stalk_comap_coordIdeal, blow_rawMap, blowCoords_self, stalk_coordIdeal]

lemma comap_blow_coordSpan {i : n} (hi : i ∈ C) :
    (coordSpan S C).comap (blow S C i) = coordIdeal S i :=
  ext_stalk fun _ ↦ by
    simp only [stalk_comap_coordSpan, blow_rawMap_apply, stalk_coordIdeal]
    exact span_blowCoords C hi _

lemma blow_lift (f : X ⟶ 𝔸(n; S)) (w : n → Γ(X, ⊤))
    (e : ∀ i, f.appTop (coord S i) = w i)
    (hr : w i ∈ nonZeroDivisors _)
    (hd : ∀ j ∈ C, w i ∣ w j) : ∃! g, g ≫ blow S C i = f := by
  obtain ⟨z,hz⟩ := exists_blowCoords C i w hd
  let g := homOfVector (f ≫ 𝔸(n; S) ↘ S) z
  have og : g ≫ 𝔸(n; S) ↘ S = f ≫ 𝔸(n; S) ↘ S := homOfVector_over ..
  have cg : (fun j ↦ g.appTop (coord S j)) = z := funext (homOfVector_appTop_coord _ _)
  refine ⟨g, hom_ext (by rw [Category.assoc, blow_over, og]) (fun j ↦ by
    rw [comp_blow_appTop_coord, cg, hz, e]), ?_⟩
  intro g' he
  change g' ≫ blow S C i = f at he
  have cg' : (fun j ↦ g'.appTop (coord S j)) = z :=
    blowCoords_unique C i hr (funext fun j ↦ by rw [← comp_blow_appTop_coord, he, e]) hz
  exact hom_ext (by rw [og, ← he, Category.assoc, blow_over])
    (fun j ↦ congrFun (cg'.trans cg.symm) j)

lemma final_blow [Finite n] {i : n} (hi : i ∈ C) :
    Final (chartCondition (coordIdeal_le S C hi)) (blow S C i) where
  good := by
    change ((coordSpan S C).comap (blow S C i)).IsCartier
    rw [comap_blow_coordSpan S C hi]
    exact isCartier_coordIdeal ..
  holds x := by
    change ((coordSpan S C).comap (blow S C i)).stalk x ≤
      ((coordIdeal S i).comap (blow S C i)).stalk x
    rw [comap_blow_coordSpan S C hi, comap_blow_coordIdeal]
  lift {X} f hf hc := by
    have hle (x : X) : ((coordSpan S C).comap f).stalk x ≤
        Ideal.span {X.germOs ⊤ x trivial (f.appTop (coord S i))} := by
      rw [← rawMap_apply, ← stalk_comap_coordIdeal]
      exact hc x
    change ((coordSpan S C).comap f).IsCartier at hf
    have hr (x : X) (_ : x ∈ (⊤ : X.Opens)) :=
      (hf.principal x).of_le_span (hle x)
    refine blow_lift S C i f _ (fun _ ↦ rfl) (nonZeroDivisors_of_germOs _ hr) fun j hj ↦
      dvd_of_germOs _ _ hr fun x _ ↦ Ideal.mem_span_singleton.mp (hle x ?_)
    rw [stalk_comap_coordSpan, ← rawMap_apply]
    exact Ideal.subset_span ⟨⟨j,hj⟩,rfl⟩

end AffineSpace

namespace Scheme.IdealSheafData.IsBlowup

open AffineSpace

variable [Finite n] {C : Set n} {p : X ⟶ 𝔸(n; S)}
  (h : (coordSpan S C).IsBlowup p) (i : n) (hi : i ∈ C)

/-- Explicit chart on the blowup of a coordinate subspace. -/
def affineSpaceChart (i : n) (hi : i ∈ C) : 𝔸(n; S) ⟶ X :=
  h.lift (blow S C i) (final_blow S C hi).good

@[reassoc (attr := simp)]
lemma affineSpaceChart_fac : h.affineSpaceChart i hi ≫ p = blow S C i :=
  h.lift_fac ..

instance : IsOpenImmersion (h.affineSpaceChart i hi) :=
  (h.final.inclusion (final_blow S C hi) le_top _ (h.affineSpaceChart_fac i hi)).1

lemma range_affineSpaceChart :
    Set.range (h.affineSpaceChart i hi) = h.chart (coordIdeal_le S C hi) :=
  Set.ext (h.final.inclusion (final_blow S C hi) le_top _ (h.affineSpaceChart_fac i hi)).2

lemma mem_range_affineSpaceChart (x : X) :
    x ∈ Set.range (h.affineSpaceChart i hi) ↔ ((coordSpan S C).comap p).stalk x ≤
      Ideal.span {p.rawMap (AffineSpace.raw S i) x} := by
  rw [range_affineSpaceChart, ← stalk_comap_coordIdeal]
  rfl

lemma exists_affineSpaceChart (x : X) :
    ∃ (i : n) (hi : i ∈ C), x ∈ Set.range (h.affineSpaceChart i hi) := by
  obtain ⟨⟨j,hj⟩,hj'⟩ := exists_le_stalk_comap _ h.isCartier
    (fun j : C ↦ coordIdeal S j.val) rfl x
  exact ⟨j,hj,by rw [h.range_affineSpaceChart]; exact hj'⟩

lemma exceptional_comap_affineSpaceChart :
    ((coordSpan S C).comap p).comap (h.affineSpaceChart i hi) = coordIdeal S i := by
  rw [← comap_comp, affineSpaceChart_fac, comap_blow_coordSpan S C hi]

end Scheme.IdealSheafData.IsBlowup

end AlgebraicGeometry
