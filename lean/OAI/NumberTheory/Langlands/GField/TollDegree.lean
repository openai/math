module

public import OAI.NumberTheory.Langlands.GField.Toll
public import OAI.NumberTheory.Langlands.PlacesContactSum

import OAI.NumberTheory.Langlands.PlacesRational

public section

namespace OAI.NumberTheory.Langlands.GField

variable [LocalContactSum] (F : GField)

lemma toll_le (p : Nat.Primes) : F.toll p ≤ 1 + (F.d.factorization p.val : ℝ) := by
  obtain ⟨v, rfl⟩ := FinPlace.p_surjective (K := F) p
  rw [toll_eq F v]
  exact v.sum_inertiaNum_le

lemma logPrime_mul_toll_le (p : Nat.Primes) :
    logPrime p * F.toll p ≤ logPrime p + Real.log F.d := by
  obtain ⟨v, rfl⟩ := FinPlace.p_surjective (K := F) p
  rw [← sum_contact F v]
  exact v.sum_contact_le

end OAI.NumberTheory.Langlands.GField
