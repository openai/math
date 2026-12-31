module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.Over
public import OAI.NumberTheory.Langlands.CompactBasic

/-!
# Passing through some finite deletion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas

open Shape Filter Topology

variable {k : Type} [Field k] (C : Canvas k)

/-- Inertia vanishes in the limit of deletion. -/
def Thins : Prop :=
  ∀ U ∈ 𝓝 (1 : C.K), ∃ S : Cof, ((C.pi (right S)).ker : Set C.K) ⊆ U

namespace Thins

variable {C} (h : C.Thins)
  {G : Type} [Group G] [TopologicalSpace G]

include h

/-- K is the projective limit (also see into_range). -/
theorem limit : IsClosedEmbedding C.D.circles.into := by
  apply C.D.circles.isClosedEmbedding_into
  intro x y d
  obtain ⟨S,hs⟩ := h _ (compl_singleton_mem_nhds (Ne.symm (div_ne_one.mpr d)))
  refine ⟨_,_,_,C.proj S,S,C.D.circles.factors_proj _, ?_⟩
  intro e
  have b : x / y ∈ (C.pi (right S)).ker := by
    change C.proj S _ = 1
    rw [map_div, e, div_self']
  exact hs b rfl

theorem has (H : OpenSubgroup C.K) : ∃ S, C.Has H (right S) :=
  h _ (H.isOpen.mem_nhds H.one_mem)
theorem attain {H : OpenSubgroup C.K} [IsLie G]
    (f : H →* G) (cf : Continuous f) :
    ∃ S, C.Has H (right S) ∧ C.Appears f (right S) := by
  obtain ⟨V, hv, v⟩ := IsLie.nss_zpow G
  have r : f ⁻¹' V ∈ 𝓝 (1 : H) :=
    cf.continuousAt.preimage_mem_nhds (by rwa [map_one])
  obtain ⟨S, hs⟩ := h _ (H.isOpen.isOpenMap_subtype_val.image_mem_nhds r)
  refine ⟨S, fun x hx => ?_, (C.appears_right_ker f _).mpr ⟨cf, fun x hx => ?_⟩⟩
  · obtain ⟨y, -, rfl⟩ := hs hx
    exact y.property
  apply v
  intro n
  rw [← map_zpow]
  have m : C.on H (right S) (x ^ n) = 1 := (C.on H _).ker.zpow_mem hx _
  obtain ⟨y, r, e⟩ := hs (show (x ^ n).val ∈ (C.pi (right S)).ker from
    congrArg (fun z : C.over H (right S) => z.val) m)
  rw [← Subtype.ext e]
  exact r

theorem descend [IsLie G] (f : C.K →ₜ* G) :
    ∃ S, ∃ g : C.Band (right S) →ₜ* G, ∀ x, g (C.pi (right S) x) = f x := by
  obtain ⟨V, hv, v⟩ := IsLie.nss_zpow G
  obtain ⟨S,hs⟩ := h (f ⁻¹' V) ((show Continuous f from f.continuous).continuousAt.preimage_mem_nhds (by rwa [map_one]))
  use S
  apply C.descend
  intro x hx
  apply v
  intro n
  rw [← map_zpow]
  exact hs ((C.pi (right S)).ker.zpow_mem hx n)

end Thins
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas
