module

public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.NormalCrossings
public import OAI.NumberTheory.Transcendence.Geo.Smooth.SNCBasic
import OAI.NumberTheory.Transcendence.Geo.Ideal.Dense
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! # Basic operations with SNC boundaries -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y S T : Scheme.{0}}

open Scheme.IdealSheafData

variable {f : X ⟶ S} {D : Set X}

lemma SNC.smooth (h : SNC f D) : Smooth f :=
  have ⟨_, _, hs, _⟩ := h
  hs.smooth

lemma SNC.nc (h : SNC f D) : NC f D := by
  intro x
  refine ⟨_, 𝟙 X, inferInstance, ⟨x, rfl⟩, ?_⟩
  rw [Category.id_comp]
  exact h

lemma snc_empty (f : X ⟶ S) [Smooth f] : SNC f ∅ := by
  refine ⟨Empty, Empty.elim, Scheme.Hom.snc_empty.mpr inferInstance, ?_⟩
  simp

lemma nc_empty (f : X ⟶ S) [Smooth f] : NC f ∅ :=
  (snc_empty f).nc

private lemma eq_iUnion {ι : Type} {I : ι → X.IdealSheafData}
    (h : ∀ x, x ∈ D ↔ ∃ i, x ∈ (I i).support) :
    D = ⋃ i, ((I i).support : Set X) :=
  Set.ext fun x => (h x).trans Set.mem_iUnion.symm

lemma SNC.isClosed (h : SNC f D) : IsClosed D := by
  obtain ⟨ι, I, hs, hD⟩ := h
  have := hs.finite
  rw [eq_iUnion hD]
  exact isClosed_iUnion_of_finite fun _ => (I _).support.isClosed

lemma SNC.dense_compl (h : SNC f D) : Dense Dᶜ := by
  obtain ⟨ι, I, hs, hD⟩ := h
  have := hs.finite
  rw [eq_iUnion hD, Set.compl_iUnion]
  apply Set.Finite.dense_sInter (Set.finite_range _)
  · rintro _ ⟨i, rfl⟩
    exact (I i).support.isClosed.isOpen_compl
  · rintro _ ⟨i, rfl⟩
    exact (hs.isCartier i).dense_compl

lemma NC.isClosed (h : NC f D) : IsClosed D := by
  refine isOpen_compl_iff.mp ?_
  refine isOpen_iff_forall_mem_open.mpr ?_
  intro x hx
  obtain ⟨Y, p, _, ⟨y, rfl⟩, hs⟩ := h x
  refine ⟨p '' (p ⁻¹' D)ᶜ, ?_, p.isOpenMap _ hs.isClosed.isOpen_compl, ⟨y, hx, rfl⟩⟩
  exact Set.image_subset_iff.mpr Set.Subset.rfl

lemma NC.dense_compl (h : NC f D) : Dense Dᶜ := by
  intro x
  obtain ⟨Y, p, _, ⟨y, rfl⟩, hs⟩ := h x
  exact closure_mono (Set.image_subset_iff.mpr Set.Subset.rfl)
    (mem_closure_image p.continuous.continuousAt (hs.dense_compl y))

lemma mem_support_comap (I : X.IdealSheafData) (p : Y ⟶ X) (y : Y) :
    y ∈ (I.comap p).support ↔ p y ∈ I.support := by
  rw [support_comap]
  rfl

lemma supports_comap {ι : Type} {I : ι → X.IdealSheafData}
    (h : ∀ x, x ∈ D ↔ ∃ i, x ∈ (I i).support) (p : Y ⟶ X) :
    ∀ y, y ∈ p ⁻¹' D ↔ ∃ i, y ∈ ((I i).comap p).support := by
  simpa only [mem_support_comap, Set.mem_preimage] using fun y => h (p y)

lemma SNC.baseChange {p : Y ⟶ X} {q : T ⟶ S} {g : Y ⟶ T}
    (sq : IsPullback p g f q) (h : SNC f D) : SNC g (p ⁻¹' D) := by
  obtain ⟨_, _, hs, hD⟩ := h
  exact ⟨_, _, hs.baseChange sq, supports_comap hD p⟩

lemma SNC.precomp (h : SNC f D) (p : Y ⟶ X) [Smooth p] :
    SNC (p ≫ f) (p ⁻¹' D) := by
  obtain ⟨_, _, hs, hD⟩ := h
  exact ⟨_, _, hs.precomp p, supports_comap hD p⟩

lemma SNC.postcomp (h : SNC f D) (g : S ⟶ T) [Smooth g] :
    SNC (f ≫ g) D := by
  obtain ⟨_, _, hs, hD⟩ := h
  exact ⟨_, _, hs.postcomp g, hD⟩

lemma SNC.comp {g : S ⟶ T} {E : Set S}
    (h : SNC f D) (h' : SNC g E) : SNC (f ≫ g) (D ∪ f ⁻¹' E) := by
  obtain ⟨_, _, hs, hD⟩ := h
  obtain ⟨_, _, ht, hE⟩ := h'
  refine ⟨_, _, hs.comp ht, ?_⟩
  intro x
  rw [Set.mem_union, hD, supports_comap hE, Sum.exists, or_comm]
  rfl

open CategoryTheory.Limits

private lemma preimage_eq {U : Scheme.{0}} (i : U ⟶ X) (p : Y ⟶ X) (D : Set X) :
    pullback.snd i p ⁻¹' (p ⁻¹' D) = pullback.fst i p ⁻¹' (i ⁻¹' D) := by
  change (pullback.snd i p ≫ p) ⁻¹' D = _
  rw [← pullback.condition]
  rfl

lemma NC.baseChange {p : Y ⟶ X} {q : T ⟶ S} {g : Y ⟶ T}
    (sq : IsPullback p g f q) (h : NC f D) : NC g (p ⁻¹' D) := by
  intro y
  obtain ⟨U, i, _, ⟨u, e⟩, hs⟩ := h (p y)
  obtain ⟨z, _, hz⟩ := Scheme.Pullback.exists_preimage_pullback u y e
  refine ⟨_, pullback.snd i p, inferInstance, ⟨z, hz⟩, ?_⟩
  rw [preimage_eq]
  exact hs.baseChange ((IsPullback.of_hasPullback i p).paste_vert sq)

lemma NC.precomp (h : NC f D) (p : Y ⟶ X) [Smooth p] :
    NC (p ≫ f) (p ⁻¹' D) := by
  intro y
  obtain ⟨U, i, _, ⟨u, e⟩, hs⟩ := h (p y)
  obtain ⟨z, _, hz⟩ := Scheme.Pullback.exists_preimage_pullback u y e
  refine ⟨_, pullback.snd i p, inferInstance, ⟨z, hz⟩, ?_⟩
  rw [preimage_eq, ← pullback.condition_assoc]
  exact hs.precomp _

end OAI.NumberTheory.Vojta.Geometry
