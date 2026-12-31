module

public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Separation.Profinite

/-!
# Compact open subgroups

Van Dantzig's theorem: a totally disconnected locally compact Hausdorff group
has a neighbourhood basis at 1 consisting of compact open subgroups. Also a
normalization lemma for a compact subgroup.
-/

@[expose] public section

open Filter Set Topology
open scoped Pointwise

namespace OAI.Topology.Langlands

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The subgroup is compact and open. -/
structure IsCO (K : Subgroup G) : Prop where
  isCompact : IsCompact (K : Set G)
  isOpen : IsOpen (K : Set G)

theorem IsCO.mem_nhds {K : Subgroup G} (hK : IsCO K) : (K : Set G) ∈ 𝓝 (1 : G) :=
  hK.isOpen.mem_nhds K.one_mem

variable [IsTopologicalGroup G]

theorem IsCO.isClosed {K : Subgroup G} (hK : IsCO K) : IsClosed (K : Set G) :=
  K.isClosed_of_isOpen hK.isOpen

theorem IsCO.inf {K L : Subgroup G} (hK : IsCO K) (hL : IsCO L) : IsCO (K ⊓ L) :=
  ⟨hK.isCompact.inter_right hL.isClosed, hK.isOpen.inter hL.isOpen⟩

theorem isOpen_left_stabilizer {s : Set G} (hc : IsCompact s) (ho : IsOpen s) :
    IsOpen (MulAction.stabilizer G s : Set G) := by
  obtain ⟨u,v,hu,_,hou,hsv,huv⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := (1 : G))) hc
      (ho.preimage continuous_mul) (by
        rintro ⟨x,y⟩ ⟨hx,hy⟩
        change x = 1 at hx
        subst x
        show 1 * y ∈ s
        simpa using hy)
  have hu1 : u ∈ 𝓝 (1 : G) := hu.mem_nhds (hou rfl)
  apply Subgroup.isOpen_of_mem_nhds (g := (1 : G))
  filter_upwards [hu1, continuousAt_inv.preimage_mem_nhds
      (show u ∈ 𝓝 (1 : G)⁻¹ by simpa)] with x hx hx'
  apply MulAction.mem_stabilizer_iff.mpr
  apply Subset.antisymm
  · rintro _ ⟨y,hy,rfl⟩
    exact huv (show (x,y) ∈ _ from ⟨hx, hsv hy⟩)
  · intro y hy
    exact ⟨x⁻¹ * y, huv (show (x⁻¹,y) ∈ _ from ⟨hx', hsv hy⟩), mul_inv_cancel_left _ _⟩

variable [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]

/-- Van Dantzig's theorem. -/
theorem exists_isCO_le {s : Set G} (hs : s ∈ 𝓝 (1 : G)) :
    ∃ K : Subgroup G, IsCO K ∧ (K : Set G) ⊆ s := by
  obtain ⟨u,huc,hu⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨v,hv,hv1,hvs⟩ :=
    loc_compact_Haus_tot_disc_of_zero_dim.mem_nhds_iff.mp (inter_mem hu hs)
  change IsClopen v at hv
  have hvc : IsCompact v := huc.of_isClosed_subset hv.1 (hvs.trans inter_subset_left)
  let K := MulAction.stabilizer G v
  have hKv : (K : Set G) ⊆ v := by
    intro x hx
    have hx' : x • v = v := MulAction.mem_stabilizer_iff.mp hx
    rw [← hx']
    exact ⟨1,hv1,mul_one x⟩
  have ho : IsOpen (K : Set G) := isOpen_left_stabilizer hvc hv.2
  exact ⟨K, ⟨hvc.of_isClosed_subset (K.isClosed_of_isOpen ho) hKv,ho⟩,
    hKv.trans (hvs.trans inter_subset_right)⟩

theorem exists_isCO_normalized {H : Subgroup G} (hH : IsCompact (H : Set G))
    {s : Set G} (hs : s ∈ 𝓝 (1 : G)) :
    ∃ K : Subgroup G, IsCO K ∧ (K : Set G) ⊆ s ∧ H ≤ Subgroup.normalizer (K : Set G) := by
  obtain ⟨L,hL,hLs⟩ := exists_isCO_le hs
  let K := ⨅ h : H, L.comap (MulAut.conj (h:G)).toMonoidHom
  have hk {x : G} : x ∈ K ↔ ∀ h ∈ H, h * x * h⁻¹ ∈ L := by
    simp [K, MulAut.conj_apply]
  have hKL : K ≤ L := fun x hx => by simpa using hk.mp hx 1 H.one_mem
  have ho : IsOpen (K : Set G) := by
    have hc : Continuous (fun p : G × G => p.1 * p.2 * p.1⁻¹) :=
      (continuous_fst.mul continuous_snd).mul continuous_fst.inv
    obtain ⟨u,v,_,hv,hhu,hv1,huv⟩ :=
      generalized_tube_lemma hH (isCompact_singleton (x := (1 : G))) (hL.isOpen.preimage hc) (by
        rintro ⟨x,y⟩ ⟨_,hy⟩
        change y = 1 at hy; subst y
        show x * 1 * x⁻¹ ∈ L
        simp)
    exact K.isOpen_of_mem_nhds (mem_of_superset (hv.mem_nhds (hv1 rfl)) fun x hx =>
      hk.mpr fun h hh => huv (show (h,x) ∈ _ from ⟨hhu hh,hx⟩))
  refine ⟨K, ⟨hL.isCompact.of_isClosed_subset (K.isClosed_of_isOpen ho) hKL, ho⟩, ?_, ?_⟩
  · exact subset_trans hKL hLs
  · apply Subgroup.le_normalizer_iff.mpr
    intro h hh k hk'
    apply hk.mpr
    intro h' hh'
    simpa [mul_assoc] using hk.mp hk' (h' * h) (H.mul_mem hh' hh)

theorem exists_isCO_ge {H : Subgroup G} (hH : IsCompact (H : Set G)) :
    ∃ K : Subgroup G, IsCO K ∧ H ≤ K := by
  obtain ⟨K,hK,_,hn⟩ := exists_isCO_normalized hH (s := Set.univ) univ_mem
  refine ⟨H ⊔ K, ⟨?_, ?_⟩, le_sup_left⟩ <;>
    rw [Subgroup.coe_mul_of_left_le_normalizer_right H K hn]
  · exact hH.mul hK.isCompact
  · exact hK.isOpen.mul_left

end OAI.Topology.Langlands
