module

public import OAI.NumberTheory.Langlands.FrobLaw
public import OAI.NumberTheory.Langlands.LFieldGroup

import OAI.NumberTheory.Langlands.PlacesRational
import OAI.NumberTheory.Langlands.LFieldVisible

/-!
# Combining label fields

Degree divisibility and ramified primes for suprema.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.GField

variable (K L : GField)

theorem d_sup_dvd : (K ⊔ L : GField).d ∣ K.d * L.d := by
  let H := K.U.toSubgroup
  let J := L.U.toSubgroup
  rw [← LField.index_U, ← K.index_U, ← L.index_U, toLField_sup, LField.U_sup]
  change (H ⊓ J).index ∣ H.index * J.index
  have he : H.relIndex J * J.index = (H ⊓ J).index := by
    simpa only [inf_top_eq, Subgroup.relIndex_top_right] using H.relIndex_inf_mul_relIndex J ⊤
  rw [← he]
  exact mul_dvd_mul (H.relIndex_dvd_index_of_normal J) dvd_rfl

private theorem aux (v : FinPlace ℚ) : v.p ∉ ramPrimes K ↔ v.Unram K := by
  rw [notMem_ramPrimes]
  apply forall_congr'
  intro w
  rw [← FinPlace.p_restrict w (algebraMap ℚ _), FinPlace.p_injective.eq_iff]

theorem ramPrimes_sup :
    ramPrimes (K ⊔ L : GField) = ramPrimes K ∪ ramPrimes L := by
  ext p
  obtain ⟨v, rfl⟩ := FinPlace.p_surjective (K := ℚ) p
  rw [← not_iff_not, Set.mem_union, not_or, aux, aux, aux, unram_sup]

end OAI.NumberTheory.Langlands.GField
