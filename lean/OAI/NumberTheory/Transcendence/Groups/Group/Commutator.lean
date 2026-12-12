module

public import OAI.NumberTheory.Transcendence.Groups.Group.Word
public import OAI.NumberTheory.Transcendence.Groups.Group.Rational
public import Mathlib.GroupTheory.Nilpotent

/-!
# Commutators in algebraic groups

If one input group is connected algebraic, commutator subgroups are again
connected algebraic. Likewise for the lower central series.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Set
open scoped Pointwise commutatorElement

variable {X : Type} [Group X] {G H : Subgroup X}

/-- Set of simple commutators. -/
def simpleCommutators (G H : Subgroup X) : Set X :=
  {x | ∃ g ∈ G, ∃ h ∈ H, ⁅g, h⁆ = x}

theorem closure_simpleCommutators : Subgroup.closure (simpleCommutators G H) = ⁅G, H⁆ := rfl

theorem simpleCommutators_eq_image :
    simpleCommutators G H = (fun p => ⁅p.1, p.2⁆) '' ((G : Set X) ×ˢ H) :=
  (image_prod _).symm

theorem simpleCommutators_subset : simpleCommutators G H ⊆ (⁅G, H⁆ : Subgroup X) :=
  Subgroup.subset_closure

theorem one_mem_simpleCommutators : 1 ∈ simpleCommutators G H :=
  ⟨1, G.one_mem, 1, H.one_mem, by simp⟩

variable [Preaffine X] [RegularMul X] [RegularInv X]

/-! ## Connectedness and closedness -/

theorem ZConnected.commutator (hG : ZConnected (G : Set X)) (H : Subgroup X) :
    ZConnected ((⁅G, H⁆ : Subgroup X) : Set X) := by
  rw [zConnected_iff_le_zIdentityComponent, Subgroup.commutator_le]
  intro x hx y hy
  have hf : Regular (fun z => ⁅z, y⁆) := regular_id'.commutatorElement regular_const
  exact (hG.image hf).subset_zIdentityComponent
    (image_subset_iff.mpr (fun _ hz => Subgroup.commutator_mem_commutator hz hy))
    ⟨1, G.one_mem, by simp⟩ (mem_image_of_mem _ hx)

theorem ZConnected.commutator' (hH : ZConnected (H : Set X)) (G : Subgroup X) :
    ZConnected ((⁅G, H⁆ : Subgroup X) : Set X) := by
  rw [Subgroup.commutator_comm]
  exact hH.commutator G

section

variable [Affine X]

omit [Preaffine X] [RegularMul X] [RegularInv X] [Affine X] in
private theorem simpleCommutators_eq_iUnion :
    simpleCommutators G H = ⋃ y : H, (fun x => ⁅x, y.val⁆) '' (G : Set X) := by
  ext
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact mem_iUnion.mpr ⟨⟨y, hy⟩, x, hx, rfl⟩
  · intro h
    obtain ⟨y, x, hx, rfl⟩ := mem_iUnion.mp h
    exact ⟨x, hx, y, y.prop, rfl⟩

theorem pow_iUnion_eq_zSubgroupClosure {ι : Type*} [Nonempty ι]
    {u : ι → Set X} (h1 : ∀ i, 1 ∈ u i) (hi : ∀ i, ZIrreducible (u i))
    (hc : ∀ i, ZConstructible (u i))
    {n : ℕ} (hn : 2 * zdim (zSubgroupClosure (⋃ i, u i) : Set X) ≤ n) :
    (⋃ i, u i) ^ n = (zSubgroupClosure (⋃ i, u i) : Set X) := by
  obtain ⟨l, he, hd⟩ := exists_list_prod_eq_zSubgroupClosure h1 hi hc
  apply Subset.antisymm (Submonoid.pow_subset (S := (zSubgroupClosure _).toSubmonoid)
    (subset_zSubgroupClosure _))
  have h (L : List ι) : (L.map u).prod ⊆ (⋃ i, u i) ^ L.length := by
    induction L with
    | nil => simp
    | cons i _ ih =>
      rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
      exact mul_subset_mul (subset_iUnion u i) ih
  obtain ⟨i⟩ := ‹Nonempty ι›
  apply (subset_of_eq he.symm).trans
  exact (h l).trans (pow_subset_pow Subset.rfl (subset_iUnion u i (h1 i)) (hd.trans hn))

theorem ZClosed.commutator (hG : ZClosed (G : Set X)) (hi : ZConnected (G : Set X))
    (H : Subgroup X) :
    ZClosed ((⁅G, H⁆ : Subgroup X) : Set X) := by
  rw [← closure_simpleCommutators, simpleCommutators_eq_iUnion]
  have hr (y : H) : Regular (fun x => ⁅x, y.val⁆) := regular_id'.commutatorElement regular_const
  exact zClosed_closure_iUnion (fun _ => ⟨1, G.one_mem, by simp⟩)
    (fun y => hi.zIrreducible_subgroup.image (hr y)) (fun y => hG.zConstructible.image (hr y))

theorem ZClosed.commutator' (hH : ZClosed (H : Set X)) (hi : ZConnected (H : Set X))
    (G : Subgroup X) :
    ZClosed ((⁅G, H⁆ : Subgroup X) : Set X) := by
  rw [Subgroup.commutator_comm]
  exact hH.commutator hi G

theorem pow_simpleCommutators (hG : ZClosed (G : Set X)) (hi : ZConnected (G : Set X))
    {n : ℕ} (hn : 2 * zdim ((⁅G, H⁆ : Subgroup X) : Set X) ≤ n) :
    simpleCommutators G H ^ n = ((⁅G, H⁆ : Subgroup X) : Set X) := by
  rw [← (hG.commutator hi H).zSubgroupClosure_eq, ← closure_simpleCommutators,
    zSubgroupClosure_closure, simpleCommutators_eq_iUnion] at hn ⊢
  have hr (y : H) : Regular (fun x => ⁅x, y.val⁆) := regular_id'.commutatorElement regular_const
  refine pow_iUnion_eq_zSubgroupClosure ?_
    (fun y => hi.zIrreducible_subgroup.image (hr y)) (fun y => hG.zConstructible.image (hr y)) hn
  exact fun _ => ⟨1, G.one_mem, by simp⟩

end

/-! ## Commutation with closure -/

theorem commutator_zSubgroupClosure_le (G H : Subgroup X) :
    ⁅zSubgroupClosure (G : Set X), zSubgroupClosure (H : Set X)⁆ ≤
      zSubgroupClosure ((⁅G, H⁆ : Subgroup X) : Set X) := by
  rw [Subgroup.commutator_le]
  intro x hx y hy
  rw [mem_zSubgroupClosure] at hx hy ⊢
  have hm : MapsTo (fun p => ⁅p.1, p.2⁆) ((G : Set X) ×ˢ H) ((⁅G, H⁆ : Subgroup X) : Set X) :=
    fun _ h => Subgroup.commutator_mem_commutator h.1 h.2
  exact (regular_fst.commutatorElement regular_snd).mapsTo_zClosure hm
    (show (x, y) ∈ _ by rw [zClosure_prod]; exact ⟨hx, hy⟩)

theorem commutator_zSubgroupClosure [Affine X]
    (hG : ZConnected (G : Set X)) (H : Subgroup X) :
    ⁅zSubgroupClosure (G : Set X), zSubgroupClosure (H : Set X)⁆ =
      zSubgroupClosure ((⁅G, H⁆ : Subgroup X) : Set X) :=
  le_antisymm (commutator_zSubgroupClosure_le G H) (zSubgroupClosure_minimal
    (Subgroup.commutator_mono (subset_zSubgroupClosure _) (subset_zSubgroupClosure _))
    ((zClosed_zSubgroupClosure _).commutator (hG.zSubgroupClosure G.one_mem) _))

theorem ZClosed.commutator_zSubgroupClosure [Affine X]
    (hG : ZClosed (G : Set X)) (hi : ZConnected (G : Set X)) (H : Subgroup X) :
    ⁅G, zSubgroupClosure (H : Set X)⁆ = ⁅G, H⁆ := by
  simpa only [hG.zSubgroupClosure_eq, (hG.commutator hi H).zSubgroupClosure_eq]
    using Groups.commutator_zSubgroupClosure hi H

/-! ## Series -/

theorem ZConnected.lowerCentralSeries (hG : ZConnected (G : Set X)) (n : ℕ) :
    ZConnected (G.lowerCentralSeries n : Set X) := by
  cases n with
  | zero => exact hG
  | succ _ => exact hG.commutator' _

theorem ZClosed.lowerCentralSeries [Affine X] (hG : ZClosed (G : Set X))
    (hi : ZConnected (G : Set X)) (n : ℕ) :
    ZClosed (G.lowerCentralSeries n : Set X) := by
  cases n with
  | zero => exact hG
  | succ _ => exact hG.commutator' hi _

theorem lowerCentralSeries_zSubgroupClosure_le (G : Subgroup X) (n : ℕ) :
    (zSubgroupClosure (G : Set X)).lowerCentralSeries n ≤
      zSubgroupClosure (G.lowerCentralSeries n : Set X) := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_succ]
    exact (Subgroup.commutator_mono ih le_rfl).trans (commutator_zSubgroupClosure_le _ _)

theorem lowerCentralSeries_zSubgroupClosure [Affine X] (hG : ZConnected (G : Set X)) (n : ℕ) :
    (zSubgroupClosure (G : Set X)).lowerCentralSeries n =
      zSubgroupClosure (G.lowerCentralSeries n : Set X) :=
  le_antisymm (lowerCentralSeries_zSubgroupClosure_le G n)
    (zSubgroupClosure_minimal (Subgroup.lowerCentralSeries_mono n (subset_zSubgroupClosure _))
      ((zClosed_zSubgroupClosure _).lowerCentralSeries (hG.zSubgroupClosure G.one_mem) n))

omit [Preaffine X] [RegularMul X] [RegularInv X] in
theorem DefinedOver.lowerCentralSeries [HasSigma X] [TwistMul X]
    {K : Type} [Field K] [Algebra K ℂ] (hG : DefinedOver K (G : Set X)) (n : ℕ) :
    DefinedOver K (G.lowerCentralSeries n : Set X) := by
  induction n with
  | zero => exact hG
  | succ _ ih => exact ih.commutator hG

end OAI.NumberTheory.Transcendence.Groups
