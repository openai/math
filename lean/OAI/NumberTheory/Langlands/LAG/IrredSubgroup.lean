module

public import OAI.NumberTheory.Langlands.LAG.Topology
public import OAI.NumberTheory.Langlands.LAG.Affine
public import Mathlib.GroupTheory.Index
import Mathlib.Topology.Algebra.Group.ClosedSubgroup

/-!
# Irreducible identity component in a monoid representation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LAG

open Set

variable {k : Type} [Field k]

/-- Noetherian induction with irreducible base case (also on nonclosed sets). -/
lemma irred_induction {X : Type*} [Coord k X] [Affine k X]
    {P : Set X → Prop} (empty : P ∅) (union : ∀ a b, P a → P b → P (a ∪ b))
    (irred : ∀ a, ZIrred k a → P a) (s : Set X) : P s := by
  suffices ∀ u : Set X, ZClosed k u → ∀ s ⊆ u, P s from this univ zClosed_univ s (subset_univ _)
  intro u hu
  refine zClosed_induction k (P := fun u => ∀ s ⊆ u, P s) ?_ hu
  intro v hv ih s hs
  rcases s.eq_empty_or_nonempty with rfl | hn
  · exact empty
  by_cases h : ∀ a b, ZClosed k a → ZClosed k b → s ⊆ a ∪ b → s ⊆ a ∨ s ⊆ b
  · exact irred s ⟨hn, h _ _⟩
  push Not at h
  obtain ⟨a, b, ha, hb, hab, hna, hnb⟩ := h
  rw [← inter_eq_self_of_subset_left hab, inter_union_distrib_left]
  have recStep {a} (ha : ZClosed k a) (hna : ¬ s ⊆ a) : P (s ∩ a) :=
    ih _ (hv.inter ha)
      ⟨inter_subset_left, fun h => hna (hs.trans (h.trans inter_subset_right))⟩ _
      (inter_subset_inter_left _ hs)
  exact union _ _ (recStep ha hna) (recStep hb hnb)

variable {M : Type*} [Monoid M] [Coord k M]

private lemma greatest_irred (hr : Regular k (fun x : M × M => x.1 * x.2))
    {r : Set M} (hr₁ : 1 ∈ r) (hr₂ : ∀ ⦃a b⦄, a ∈ r → b ∈ r → a * b ∈ r) :
    ∃ C ⊆ r, ZIrred k C ∧ (1 : M) ∈ C ∧
      ∀ s ⊆ r, ZIrred k s → (1 : M) ∈ s → s ⊆ C := by
  let ι := {s // s ⊆ r ∧ ZIrred k s ∧ (1 : M) ∈ s}
  let i : ι := ⟨{1}, singleton_subset_iff.mpr hr₁, zIrred_singleton, rfl⟩
  have : Nonempty ι := ⟨i⟩
  refine ⟨⋃ j : ι, j.val, iUnion_subset fun j => j.property.1,
    zIrred_iUnion ?_ (fun j => j.property.2.1), mem_iUnion.mpr ⟨i, rfl⟩,
    fun s hs hi h₁ => subset_iUnion (fun j : ι => j.val) (⟨s, hs, hi, h₁⟩ : ι)⟩
  rintro ⟨a, ha, ia, a₁⟩ ⟨b, hb, ib, b₁⟩
  refine ⟨⟨_, ?_, (ia.prod ib).image hr, ⟨(1, 1), ⟨a₁, b₁⟩, mul_one _⟩⟩,
    fun x hx => ⟨(x, 1), ⟨hx, b₁⟩, mul_one _⟩,
    fun x hx => ⟨(1, x), ⟨a₁, hx⟩, one_mul _⟩⟩
  exact image_subset_iff.mpr fun _ h => hr₂ (ha h.1) (hb h.2)

variable {G : Type*} [Group G]

/-- For a representation into an affine monoid there is an open subgroup of
finite index with irreducible image. -/
lemma exists_irred_subgroup [Affine k M] [TopologicalSpace k] [T1Space k]
    [TopologicalSpace M] [CompatibleTopology k M] [TopologicalSpace G] [IsTopologicalGroup G]
    (hr : Regular k (fun x : M × M => x.1 * x.2))
    (f : G →* M) (hf : Continuous f) :
    ∃ H : Subgroup G, IsOpen (H : Set G) ∧ H.FiniteIndex ∧ ZIrred k (f '' H) := by
  have mul {a b} (ha : a ∈ range f) (hb : b ∈ range f) : a * b ∈ range f := by
    obtain ⟨x, rfl⟩ := ha
    obtain ⟨y, rfl⟩ := hb
    exact ⟨_, map_mul f x y⟩
  obtain ⟨C, sub, hi, hone, greatest⟩ := greatest_irred hr (r := range f) ⟨1, map_one f⟩ @mul
  have pair {s} (hs : s ⊆ range f) (hsi : ZIrred k s) {x y : G}
      (hx : f x ∈ s) (hy : f y ∈ s) : f (x⁻¹ * y) ∈ C := by
    let m (z : M) := f x⁻¹ * z
    have hm : Regular k m := hr.comp (regular_const.prodMk regular_id)
    have sub' : m '' s ⊆ range f :=
      image_subset_iff.mpr fun _ h => mul (mem_range_self _) (hs h)
    have mem : 1 ∈ m '' s := ⟨_, hx, by unfold m; rw [← map_mul, inv_mul_cancel, map_one]⟩
    exact greatest _ sub' (hsi.image hm) mem ⟨_, hy, (map_mul ..).symm⟩
  have one : f 1 ∈ C := by rwa [map_one]
  have inv {x} (hx : f x ∈ C) : f x⁻¹ ∈ C := by simpa using pair sub hi hx one
  let H : Subgroup G := {
    carrier := f ⁻¹' C
    one_mem' := one
    mul_mem' := fun {x y} hx hy => by
      change f (x * y) ∈ C
      simpa only [inv_inv] using pair sub hi (inv hx) hy
    inv_mem' := inv
  }
  have idx : H.FiniteIndex := by
    let q : G → G ⧸ H := QuotientGroup.mk
    have claim (s : Set M) : s ⊆ range f → (q '' (f ⁻¹' s)).Finite := by
      refine irred_induction (k := k)
        (P := fun s => s ⊆ range f → (q '' (f ⁻¹' s)).Finite) ?_ ?_ ?_ s
      · simp
      · intro a b ha hb h
        rw [preimage_union, image_union]
        exact (ha (subset_union_left.trans h)).union (hb (subset_union_right.trans h))
      · intro a ia ha
        refine Set.Subsingleton.finite ?_
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
        exact QuotientGroup.eq.mpr (pair ha ia hx hy)
    rw [Subgroup.finiteIndex_iff_finite_quotient, ← finite_univ_iff]
    have h := claim _ Subset.rfl
    have surj : Function.Surjective q := QuotientGroup.mk_surjective
    rwa [preimage_range, image_univ, surj.range_eq] at h
  have closed : IsClosed (H : Set G) := by
    have eq : (H : Set G) = f ⁻¹' zClosure k C := by
      let D := range f ∩ zClosure k C
      have h : C ⊆ D := subset_inter sub subset_zClosure
      have h' := greatest D inter_subset_left
        (hi.of_subset_zClosure h inter_subset_right) (h hone)
      apply subset_antisymm
      · change f ⁻¹' C ⊆ _
        exact preimage_mono subset_zClosure
      · exact fun _ hx => h' ⟨mem_range_self _, hx⟩
    rw [eq]
    exact zClosed_zClosure.isClosed.preimage hf
  refine ⟨H, H.isOpen_of_isClosed_of_finiteIndex closed, idx, ?_⟩
  change ZIrred k (f '' (f ⁻¹' C))
  rwa [image_preimage_eq_of_subset sub]

end OAI.NumberTheory.Langlands.LAG
