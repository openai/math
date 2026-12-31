module

public import OAI.NumberTheory.Langlands.Witt.Laurent.Fil

public section

namespace OAI.NumberTheory.Langlands.Witt.Laurent

open Langlands
open Langlands.AG

variable {p : ℕ} [Fact p.Prime]
variable {R : Type*} [CommRing R] [PerfectRing R p] [ZeroCast R p]
variable {x y : Laurent p R}

lemma digit_add_of_disjoint (h : ∀ i, x.digit i = 0 ∨ y.digit i = 0) (i : ℤ) :
    (x+y).digit i = x.digit i + y.digit i := by
  obtain ⟨a, ha⟩ := x.exists_fil
  obtain ⟨b, hb⟩ := y.exists_fil
  let c := min (min a b) i
  obtain ⟨u, rfl⟩ := fil_iff.mp (ha.weaken (show c ≤ a by dsimp [c]; omega))
  obtain ⟨v, rfl⟩ := fil_iff.mp (hb.weaken (show c ≤ b by dsimp [c]; omega))
  rw [← mul_add, ← map_add]
  simp only [digit_pz_mul] at h ⊢
  have hd (j : ℕ) : u.digit j = 0 ∨ v.digit j = 0 := by simpa using h (j+c)
  have hc (j : ℕ) : u.coeff j = 0 ∨ v.coeff j = 0 := by
    rw [← WittVector.digit_pow, ← WittVector.digit_pow]
    rcases hd j with h' | h' <;> simp [h', (Fact.out : p.Prime).ne_zero]
  obtain ⟨j, hj⟩ : ∃ j : ℕ, i-c = j := ⟨(i-c).toNat, by dsimp [c]; omega⟩
  rw [hj]
  simp only [digit_of_nat]
  apply (powMulEquiv R (p^j)).injective
  rw [powMulEquiv_apply, WittVector.digit_pow, WittVector.coeff_add_of_disjoint j u v hc]

  cases subsingleton_or_nontrivial R
  · exact Subsingleton.elim ..
  have := ZeroCast.charP R p
  rw [powMulEquiv_apply, add_pow_char_pow, WittVector.digit_pow, WittVector.digit_pow]

lemma digit_split {a : ℤ} (h : ∀ i, y.digit i = if i < a then x.digit i else 0) (i : ℤ) :
    (x-y).digit i = if i < a then 0 else x.digit i := by
  have hxy : (x-y).Fil a := fil_sub_iff.mpr fun j hj => by rw [h, ite_eq_left hj]
  split
  · exact hxy i ‹_›
  case isFalse hi =>
    have hd (j) : (x-y).digit j = 0 ∨ y.digit j = 0 := by
      by_cases hj : j < a
      · exact .inl (hxy j hj)
      · right; rw [h, ite_eq_right hj]
    simpa [h i, hi] using (digit_add_of_disjoint hd i).symm

end OAI.NumberTheory.Langlands.Witt.Laurent
