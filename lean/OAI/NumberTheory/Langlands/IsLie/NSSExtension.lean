module

public import OAI.NumberTheory.Langlands.CompactBasic

/-! No-small-subgroups lemmas for extensions. -/

public section
namespace OAI.NumberTheory.Langlands.IsLie
open Filter Topology Set

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

/-- NSS is closed under extensions. -/
theorem extension [IsLie H] (f : G →* H) (hc : Continuous f) [IsLie f.ker] :
    IsLie G := by
  obtain ⟨U, hu, hU⟩ := nss_zpow H
  obtain ⟨V, hv, hV⟩ := nss_zpow f.ker
  rw [nhds_subtype] at hv
  obtain ⟨W, hw, hW⟩ := hv
  have : f ⁻¹' U ∈ 𝓝 1 := hc.continuousAt.preimage_mem_nhds (by simpa using hu)
  refine of_zpow (inter_mem this hw) fun x hx ↦ ?_
  have hx0 : x ∈ f.ker := hU _ (fun n ↦ by rw [← map_zpow]; exact (hx n).1)
  have h := hV ⟨x,hx0⟩ (fun n ↦ hW (hx n).2)
  exact congrArg Subtype.val h

/-- NSS descends along open homomorphisms injective near 1. -/
theorem codomain_of_open_injOn [ContinuousMul G] [IsLie G] (f : G →* H) (ho : IsOpenMap f)
    {U : Set G} (hU : U ∈ 𝓝 1) (hi : U.InjOn f) : IsLie H := by
  obtain ⟨V, hV, hv⟩ := nss_zpow G
  obtain ⟨W, hW, hw⟩ := exists_nhds_one_split (inter_mem hU hV)
  have hw' : W ⊆ U ∩ V := fun x hx ↦ by
    simpa using hw x hx 1 (mem_of_mem_nhds hW)
  refine ⟨_, by simpa using ho.image_mem_nhds hW, fun S hS ↦ ?_⟩
  -- Lift any sufficiently small subgroup to G.
  choose g hg hfg using fun y : S ↦ hS y.2
  let s : S →* G := ⟨⟨g, hi (hw' (hg 1)).1 (mem_of_mem_nhds hU) (by rw [hfg, map_one]; rfl)⟩,
    fun x y ↦ hi (hw' (hg _)).1 (hw _ (hg x) _ (hg y)).1 (by rw [map_mul, hfg, hfg, hfg]; rfl)⟩
  have hs (y : S) : s y = 1 := hv _ (fun n ↦ by rw [← map_zpow]; exact (hw' (hg _)).2)
  exact S.eq_bot_iff_forall.mpr fun y hy ↦ (hfg ⟨y,hy⟩).symm.trans
    (show f (s ⟨_,hy⟩) = 1 by rw [hs, map_one])

end OAI.NumberTheory.Langlands.IsLie
