module

public import OAI.NumberTheory.Transcendence.MixedTate.Cell.Sub
public import OAI.NumberTheory.Transcendence.Geo.Affine.Low
public import OAI.NumberTheory.Transcendence.Geo.Point.Sub

/-! # Skeleton through prescribed finite-dimensional supports

Given supports at each term of a cell of dimensions not exceeding a
fixed bound minus term degree, constructs a closed subcell through those
supports obeying the same bounds. Furthermore the differential of the
subcell lands in a further such skeleton, with the bound lowered by
one. Dimensions throughout are in the sense of `Scheme.Low`.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry
open FreeAbelianGroup

namespace OAI.NumberTheory.Transcendence.Cell

open ZArrow

universe v u

/-! ## TwoTier subcells -/

section
variable {C : Type u} [Category.{v} C]
variable {A : Cell C}

/-- Data for forming nested subcells: given monics
`Y i ⟶ X i ⟶ A.X i`, assume that the differential from `X` lands
in `Y`. -/
structure TwoTier (A : Cell C) where
  X : A.ι → C
  f : ∀ i, X i ⟶ A.X i
  Y : A.ι → C
  g : ∀ i, Y i ⟶ X i
  mono_f : ∀ i, Mono (f i)
  mono_g : ∀ i, Mono (g i)
  factor : ∀ i j, ∃ a, comp a (of (g j ≫ f j)) = comp (of (f i)) (A.d i j)

variable (B : TwoTier A)
namespace TwoTier

attribute [instance] mono_f mono_g

abbrev outer : A.Subcell where
  X := B.X
  f := B.f
  mono := B.mono_f
  stable i j := by
    obtain ⟨a, ha⟩ := B.factor i j
    exact ⟨comp a (of (B.g j)), by rwa [ZArrow.assoc, of_comp_of]⟩

lemma inner_factor (i j : A.ι) :
    ∃ a, comp a (of (B.g j)) = B.outer.cell.d i j := by
  obtain ⟨a, ha⟩ := B.factor i j
  refine ⟨a, (cancel_of_mono (B.outer.f j)).mp ?_⟩
  rw [ZArrow.assoc, of_comp_of]
  exact ha.trans (B.outer.d_f i j).symm

abbrev inner : B.outer.cell.Subcell where
  X := B.Y
  f := B.g
  mono := B.mono_g
  stable i j := by
    obtain ⟨a, ha⟩ := B.inner_factor i j
    exact ⟨comp (of (B.g i)) a, by rw [ZArrow.assoc, ha]⟩

lemma catches : B.inner.Catches :=
  B.inner_factor

end TwoTier
end

variable {S : Scheme.{u}} (A : Cell (SFT S))

/-! ## Supports -/

section

variable (s : ∀ i, Set (A.X i).X)

/-- All images from `s` arriving at the given term in one to `m` steps. -/
private def incoming : ℕ → ∀ j, Set (A.X j).X
  | 0 => fun _ => ∅
  | m+1 => fun j => ⋃ i : A.ι, ⋃ f ∈ (A.d i j).support, f.hom '' (s i ∪ incoming m i)

variable {A s}

private lemma incoming_deg {i j : A.ι} {f : A.X i ⟶ A.X j}
    (hf : f ∈ (A.d i j).support) : A.deg i = A.deg j + 1 := by
  by_contra h
  rw [A.d_deg i j h, support_zero] at hf
  exact Finset.notMem_empty f hf

private lemma incoming_low {n : ℤ} (h : ∀ i, (A.X i).X.Low (s i) (n - A.deg i))
    (m : ℕ) (j : A.ι) :
    (A.X j).X.Low (incoming A s m j) (n - A.deg j - 1) := by
  induction m generalizing j with
  | zero => exact .empty
  | succ m ih =>
    rw [incoming]
    refine .iUnion fun i => Scheme.Low.biUnion ((A.d i j).support.finite_toSet) ?_
    intro f hf
    have := incoming_deg hf
    exact (((h i).union ((ih i).mono (by omega))).image f.hom).mono (by omega)

open TopologicalSpace

private lemma supports {n : ℤ} (h : ∀ i, (A.X i).X.Low (s i) (n - A.deg i)) :
    ∃ t u : ∀ i, Closeds (A.X i).X,
      (∀ i, s i ⊆ t i) ∧
      (∀ i, u i ≤ t i) ∧
      (∀ i, (A.X i).X.Low (t i) (n - A.deg i)) ∧
      (∀ i, (A.X i).X.Low (u i) (n - A.deg i - 1)) ∧
      ∀ i j, ∀ f ∈ (A.d i j).support, f.hom '' (t i) ⊆ u j := by
  obtain ⟨b, hb⟩ := (Set.finite_range A.deg).bddAbove
  let m (i : A.ι) := (b - A.deg i).toNat
  refine ⟨fun i => .closure (s i ∪ incoming A s (m i) i),
    fun i => .closure (incoming A s (m i) i), ?_, ?_, ?_, ?_, ?_⟩
  · exact fun i x hx => subset_closure (Or.inl hx)
  · exact fun i => closure_mono Set.subset_union_right
  · exact fun i => ((h i).union ((incoming_low h (m i) i).mono (by omega))).closure
  · exact fun i => (incoming_low h (m i) i).closure
  · intro i j f hf
    have hji : m j = m i + 1 := by
      have hi : A.deg i ≤ b := hb (Set.mem_range_self _)
      have := incoming_deg hf
      unfold m
      omega
    refine (image_closure_subset_closure_image f.hom.continuous).trans (closure_mono ?_)
    rw [hji, incoming]
    exact fun x hx => Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion₂.mpr ⟨f, hf, hx⟩⟩

end

/-! ## Closed subcells -/

open TopologicalSpace Scheme.IdealSheafData

private def nested (t u : ∀ i, Closeds (A.X i).X) (hle : ∀ i, u i ≤ t i)
    (h : ∀ i j, ∀ f ∈ (A.d i j).support, f.hom '' (t i) ⊆ u j) : TwoTier A where
  X i := (A.X i).closedSub (vanishingIdeal (t i))
  f i := (A.X i).closedImm _
  Y i := (A.X i).closedSub (vanishingIdeal (u i))
  g i := (A.X i).closedIncl (vanishingIdeal_antimono (hle i))
  mono_f i := inferInstance
  mono_g i := by
    refine mono_of_mono_fac ((A.X i).closedIncl_imm _)
  factor i j := by
    rw [SFT.closedIncl_imm]
    refine factors_of_support _ _ _ fun f hf => ?_
    refine ⟨_, f.closedSub_imm _ _ ?_⟩
    rw [← le_map_iff_comap_le, map_vanishingIdeal]
    exact vanishingIdeal_antimono (Closeds.closure_le.mpr (h i j f hf))

variable {A}

/-- Closed skeleton through given supports. `X` has the original
dimension bound, `Y` one lower, and the differential lands in `Y`. -/
theorem exists_skeleton {n : ℤ} {s : ∀ i, Set (A.X i).X}
    (h : ∀ i, (A.X i).X.Low (s i) (n - A.deg i)) :
    ∃ (X : A.Subcell) (Y : X.cell.Subcell),
      (∀ i, IsClosedImmersion (X.f i).hom) ∧
      (∀ i, IsClosedImmersion (Y.f i).hom) ∧
      (∀ i, s i ⊆ Set.range (X.f i).hom) ∧
      (∀ i, (A.X i).X.Low (Set.range (X.f i).hom) (n - A.deg i)) ∧
      (∀ i : A.ι, (A.X i).X.Low (Set.range (Y.f i ≫ X.f i).hom) (n - A.deg i - 1)) ∧
      Y.Catches := by
  obtain ⟨t, u, hs, hle, ht, hu, k⟩ := supports h
  let B := nested A t u hle k
  have hr (i : A.ι) (Z : Closeds (A.X i).X) :
      Set.range ((A.X i).closedImm (vanishingIdeal Z)).hom = Z := by
    rw [SFT.closedImm_hom, range_subschemeι, coe_support_vanishingIdeal]
  have r (i : A.ι) : Set.range (B.outer.f i).hom = t i := hr i _
  refine ⟨B.outer, B.inner, ?_, ?_, ?_, ?_, ?_, B.catches⟩
  · intro i
    change IsClosedImmersion ((A.X i).closedImm _).hom
    infer_instance
  · intro i
    change IsClosedImmersion ((A.X i).closedIncl (vanishingIdeal_antimono (hle i))).hom
    rw [SFT.closedIncl_hom]
    infer_instance
  · exact fun i => (r i).symm ▸ hs i
  · exact fun i => (r i).symm ▸ ht i
  · intro i
    change (A.X i).X.Low (Set.range
      ((A.X i).closedIncl (vanishingIdeal_antimono (hle i)) ≫ (A.X i).closedImm _).hom) _
    rw [SFT.closedIncl_imm, hr]
    exact hu i

end OAI.NumberTheory.Transcendence.Cell
