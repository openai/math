module

public import OAI.NumberTheory.Langlands.LieQuotient.Quotient
import OAI.NumberTheory.Langlands.QuotientSeparation
import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Level kernels under open restrictions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LieQuotient


open Topology Filter

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]

theorem finite_kernel (H : Subgroup K) (h : IsOpen (H : Set K)) :
    ∃ q : LieQuotient K, Finite q.G ∧ q.kernel ≤ H := by
  have c : Continuous (fun p : K × K => p.1 * p.2 * p.1⁻¹) :=
    (continuous_fst.mul continuous_snd).mul continuous_fst.inv
  obtain ⟨_,_,_,hv,hu,he,hp⟩ := generalized_tube_lemma isCompact_univ
    (isCompact_singleton (x := (1 : K))) (h.preimage c)
    (by rintro ⟨x,y⟩ ⟨-,rfl : y = 1⟩; simp)
  have op : IsOpen (H.normalCore : Set K) :=
    H.normalCore.isOpen_of_mem_nhds (mem_of_superset (hv.mem_nhds (he rfl)) (fun x hx y =>
      hp (a := (y,x)) ⟨hu trivial,hx⟩))
  have : DiscreteTopology (K ⧸ H.normalCore) := QuotientGroup.discreteTopology op
  have : Finite (K ⧸ H.normalCore) := finite_of_compact_of_discrete
  let f : K →ₜ* K ⧸ H.normalCore := ⟨QuotientGroup.mk' _, QuotientGroup.continuous_mk⟩
  have e : (ofHom f).kernel = H.normalCore := QuotientGroup.ker_mk' _
  exact ⟨ofHom f,Finite.of_injective _ (ofHomIncl_injective f),by rw [e]; exact H.normalCore_le⟩

variable [T2Space K] {A : Type*} [Group A] [TopologicalSpace A]
  {G : Type*} [Group G] [TopologicalSpace G] [IsLie G]

theorem kernel_open (f : K →ₜ* A) (H : Subgroup A) (h : IsOpen (H : Set A))
    (φ : H →ₜ* G) :
    ∃ q : LieQuotient K, ∀ x ∈ q.kernel, ∃ y ∈ φ.ker, y.val = f x := by
  obtain ⟨s,hs,he⟩ := IsLie.nss_zpow G
  have m : φ ⁻¹' s ∈ 𝓝 1 := ((map_continuous φ).tendsto 1) (by rwa [map_one])
  have n : (Subtype.val '' (φ ⁻¹' s)) ∈ 𝓝 (1 : A) :=
    h.isOpenMap_subtype_val.image_mem_nhds m
  have t : Tendsto f (𝓝 1) (𝓝 1) := by simpa using (map_continuous f).tendsto 1
  obtain ⟨q,hq⟩ := exists_kernel_subset (mem_map.mp (t n))
  refine ⟨q,fun x hx => ?_⟩
  obtain ⟨y,-,hy⟩ := hq hx
  refine ⟨y,he _ (fun m => ?_),hy⟩
  obtain ⟨z,hz,e⟩ := hq (q.kernel.zpow_mem hx m)
  have : z = y ^ m := Subtype.ext (by rw [e, map_zpow, ← hy]; rfl)
  rw [← map_zpow, ← this]
  exact hz

end OAI.NumberTheory.Langlands.LieQuotient
