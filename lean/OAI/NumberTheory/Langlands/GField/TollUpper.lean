module

public import OAI.NumberTheory.Langlands.GField.Toll
public import OAI.NumberTheory.Langlands.GField.RvContact
public import OAI.NumberTheory.Langlands.AbsGal.Abs

import OAI.NumberTheory.Langlands.Ram.Projection
import OAI.NumberTheory.Langlands.Ram.GaloisSize
import OAI.NumberTheory.Langlands.LocalFieldFinite

public section

namespace OAI.NumberTheory.Langlands.GField

open Ram

variable {p : ℕ} [hp : Fact p.Prime]
  (F : GField) (α : ClosureHom ℚ ℚ_[p])

lemma toll_rv :
    F.toll ⟨p,hp.out⟩ = ∑ g : Gal(F.rvExt α/ℚ_[p]), contactR (L := F.rvExt α) g := by
  rw [← F.p_visible α, toll_eq]
  symm
  refine Fintype.sum_of_injective _ (F.rvInc_injective α) _ _ (fun i hi => ?_)
    (fun g => (F.inertiaNum_rvInc α g).symm)
  have hn : i ∉ (F.visible α).inertia ℚ := by
    apply mt (fun h => (F.visible α).inertia_le_decomp ℚ h)
    rw [← rvInc_range]
    exact hi
  change (F.visible α).contact i / _ = 0
  rw [(F.visible α).contact_eq_zero hn, zero_div]

private lemma cost (K L : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
    [Algebra K L] [NormSMulClass K L] [FiniteDimensional K L] [IsGalois K L]
    {c : ℝ} (hc : 0 < c) (h : upper K L (c-1) = ⊥) :
    ∑ g : Gal(L/K), contactR g ≤ c := by
  apply le_of_le_of_eq _ (sum_clip_contact K L hc.le)
  refine Finset.sum_le_sum fun g _ => ?_
  rw [← WithTop.coe_le_coe, coe_clip]
  rcases eq_or_ne g 1 with rfl | hn
  · simpa using ((height_pos K L).mpr hc).le
  · rw [coe_contactR hn]
    apply le_min _ le_rfl
    apply le_of_not_ge
    rw [← mem_upper_cost K L g hc, h]
    exact hn

lemma toll_of_upper {c : ℝ} (hc : 0 < c)
    (h : AbsGal.upper ℚ_[p] (c-1) ≤ (F.localProj α).ker) :
    F.toll ⟨p,hp.out⟩ ≤ c := by
  rw [F.toll_rv α]
  apply cost ℚ_[p] (F.rvExt α) hc
  rw [← map_upper]
  apply le_bot_iff.mp
  rintro _ ⟨g,hg,rfl⟩
  rw [Subgroup.mem_bot]
  apply F.rvInc_injective α
  rw [map_one]
  exact (F.rvInc_restrict α g).trans (h hg)

end OAI.NumberTheory.Langlands.GField
