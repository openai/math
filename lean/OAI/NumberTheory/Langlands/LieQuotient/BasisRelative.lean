module

public import OAI.NumberTheory.Langlands.LieQuotient.Quotient
import OAI.NumberTheory.Langlands.QuotientSeparation

public section

namespace OAI.NumberTheory.Langlands.LieQuotient

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]

/-- Lie cylinders about a closed normal subgroup. -/
theorem basis_relative (H : Subgroup K) [H.Normal] (hH : IsClosed (H : Set K))
    {U : Set K} (hU : IsOpen U) (h : (H : Set K) ⊆ U) :
    ∃ (q : LieQuotient K) (V : Set q.G), H ≤ q.proj.ker ∧ IsOpen V ∧
      1 ∈ V ∧ q.proj ⁻¹' V ⊆ U := by
  let π : K →ₜ* K ⧸ H := ⟨QuotientGroup.mk' H, QuotientGroup.continuous_mk⟩
  have h1 : 1 ∈ (π '' Uᶜ)ᶜ := by
    rintro ⟨x,hx,he⟩
    exact hx (h ((QuotientGroup.eq_one_iff x).mp he))
  obtain ⟨r,W,hW,h1,h2⟩ := basis
    ((hU.isClosed_compl.isCompact.image π.continuous).isClosed.isOpen_compl.mem_nhds h1)
  let f := r.proj.comp π
  let j := ofHomIncl f
  refine ⟨ofHom f, j ⁻¹' W, ?_, hW.preimage j.continuous, ?_, ?_⟩
  · intro x hx
    have he : π x = 1 := (QuotientGroup.eq_one_iff x).mpr hx
    change (ofHom f).proj x = 1
    apply ofHomIncl_injective f
    rw [ofHomIncl_proj, map_one]
    change r.proj (π x) = _
    rw [he,map_one]
  · change j 1 ∈ W
    simpa using h1
  · intro x hx
    change ofHomIncl f ((ofHom f).proj x) ∈ W at hx
    rw [ofHomIncl_proj] at hx
    exact by_contra fun h => h2 (a := π x) hx ⟨_,h,rfl⟩

end OAI.NumberTheory.Langlands.LieQuotient
