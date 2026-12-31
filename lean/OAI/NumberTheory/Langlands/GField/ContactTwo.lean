module

public import OAI.NumberTheory.Langlands.GField
public import OAI.NumberTheory.Langlands.FinPlace.PlacesContact
import OAI.NumberTheory.Langlands.FinPlace.ContactBasic
import OAI.NumberTheory.Langlands.GField.RvContact
import OAI.NumberTheory.Langlands.Ram.ContactTwo
import OAI.NumberTheory.Langlands.LocalFieldFinite

/-! Uniform bound on an individual contact. -/

namespace OAI.NumberTheory.Langlands.GField

variable (F : GField)

private lemma aux {p : ℕ} [hp : Fact p.Prime] (α : ClosureHom ℚ ℚ_[p])
    {s : F.G} (hs : s ∈ (F.visible α).inertia ℚ) :
    (F.visible α).inertiaNum s ≤ 2 := by
  obtain ⟨g,rfl⟩ : s ∈ (F.rvInc α).range := by
    rw [rvInc_range]; exact (F.visible α).inertia_le_decomp ℚ hs
  rw [inertiaNum_rvInc]
  exact Ram.contactR_le_two (L := F.rvExt α) g

private lemma aux' {p : ℕ} [hp : Fact p.Prime] (v : FinPlace F) (hv : v.p.val = p)
    {s : F.G} (hs : s ∈ v.inertia ℚ) : v.inertiaNum s ≤ 2 := by
  obtain ⟨α,rfl⟩ := F.exists_visible v hv
  exact aux F α hs

public lemma contact_le (v : FinPlace F) (s : F.G) : v.contact s ≤ logPrime v.p * 2 := by
  have hp : 0 < logPrime v.p := Real.log_pos (by exact_mod_cast v.p.prop.one_lt)
  by_cases hs : s ∈ v.inertia ℚ
  · rw [v.contact_eq]; exact mul_le_mul_of_nonneg_left (aux' F v rfl hs) hp.le
  rw [v.contact_eq_zero hs]; positivity

end OAI.NumberTheory.Langlands.GField
