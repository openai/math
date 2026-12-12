module

public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Separation.Profinite

/-!
# Compact open subgroups

Common conventions and some lemmas.
-/

@[expose] public section
noncomputable section

open Filter
open scoped Topology

namespace Subgroup

variable {G H : Type*} [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H]

/-- Compact open subgroup. -/
structure IsCO (K : Subgroup G) : Prop where
  isCompact : IsCompact (K : Set G)
  isOpen : IsOpen (K : Set G)

namespace IsCO

variable {K L : Subgroup G}

theorem nhds (h : K.IsCO) : (K : Set G) ∈ 𝓝 (1 : G) :=
  h.isOpen.mem_nhds K.one_mem

theorem compactSpace (h : K.IsCO) : CompactSpace K :=
  isCompact_iff_compactSpace.mp h.isCompact

theorem top [CompactSpace G] : (⊤ : Subgroup G).IsCO :=
  ⟨isCompact_univ, isOpen_univ⟩

theorem map (h : K.IsCO) {f : G →* H} (hc : Continuous f) (ho : IsOpenMap f) :
    (K.map f).IsCO :=
  ⟨h.isCompact.image hc, ho _ h.isOpen⟩

theorem prod (h : K.IsCO) {M : Subgroup H} (h' : M.IsCO) : (K.prod M).IsCO :=
  ⟨h.isCompact.prod h'.isCompact, h.isOpen.prod h'.isOpen⟩

variable [IsTopologicalGroup G]

theorem isClosed (h : K.IsCO) : IsClosed (K : Set G) :=
  K.isClosed_of_isOpen h.isOpen

theorem of_le (h : K.IsCO) (h' : IsOpen (L : Set G)) (e : L ≤ K) : L.IsCO :=
  ⟨h.isCompact.of_isClosed_subset (L.isClosed_of_isOpen h') e, h'⟩

theorem inf (h : K.IsCO) (h' : L.IsCO) : (K ⊓ L).IsCO :=
  h.of_le (h.isOpen.inter h'.isOpen) inf_le_left

omit [IsTopologicalGroup G] in
theorem subgroupOf (h : K.IsCO) (h' : IsClosed (L : Set G)) :
    (K.subgroupOf L).IsCO :=
  ⟨h'.isClosedEmbedding_subtypeVal.isCompact_preimage h.isCompact,
    h.isOpen.preimage continuous_subtype_val⟩

end IsCO

variable [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [TotallyDisconnectedSpace G]

/-- van Dantzig. -/
theorem exists_co {s : Set G} (hs : s ∈ 𝓝 (1 : G)) :
    ∃ K : Subgroup G, K.IsCO ∧ (K : Set G) ⊆ s := by
  obtain ⟨t, tc, tn⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨u, hu : IsClopen _, u1, us⟩ :=
    loc_compact_Haus_tot_disc_of_zero_dim.mem_nhds_iff.mp (inter_mem tn hs)
  have uc := tc.of_isClosed_subset hu.isClosed (fun _ hx => (us hx).1)
  obtain ⟨v, w, ov, _, v1, uw, H⟩ :=
    generalized_tube_lemma (s := {(1 : G)}) isCompact_singleton uc
      (hu.isOpen.preimage (continuous_fst.mul continuous_snd)) (by
        rintro ⟨_, x⟩ ⟨rfl : _ = _, hx⟩
        simpa using hx)
  let m (g : G) := ∀ x ∈ u, g * x ∈ u
  have hm (g) (hv : g ∈ v) : m g := fun _ h => H (a := (g, _)) ⟨hv, uw h⟩
  let K : Subgroup G :=
    { carrier := {g | m g ∧ m g⁻¹}
      one_mem' := by simpa using And.intro (hm _ (v1 rfl)) (hm _ (v1 rfl))
      mul_mem' := fun a b =>
        ⟨fun x h => by rw [mul_assoc]; exact a.1 _ (b.1 _ h),
         fun x h => by rw [mul_inv_rev, mul_assoc]; exact b.2 _ (a.2 _ h)⟩
      inv_mem' := fun a => ⟨a.2, by rw [inv_inv]; exact a.1⟩ }
  have sub : (K : Set G) ⊆ u := by
    intro g hg
    simpa using hg.1 _ u1
  have ko : IsOpen (K : Set G) := by
    apply K.isOpen_of_mem_nhds (g := 1)
    filter_upwards [ov.mem_nhds (v1 rfl), (ov.preimage continuous_inv).mem_nhds
      (show (1 : G)⁻¹ ∈ v from v1 (by simp))]
    exact fun g a b => ⟨hm _ a, hm _ b⟩
  exact ⟨K, ⟨uc.of_isClosed_subset (K.isClosed_of_isOpen ko) sub, ko⟩, fun _ h => (us (sub h)).2⟩

theorem nhds_basis_co :
    (𝓝 (1 : G)).HasBasis (fun K : Subgroup G => K.IsCO) (fun K => (K : Set G)) :=
  ⟨fun _ => ⟨exists_co, fun ⟨_, h, le⟩ => mem_of_superset h.nhds le⟩⟩

end Subgroup
