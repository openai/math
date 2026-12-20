module

public import OAI.NumberTheory.ShaAV.Mark.Good
public import OAI.NumberTheory.ShaAV.Mark.Generic

/-! ## Collecting uniformity constants for marking -/

public section

namespace SAV.Mark

open OAI.NumberTheory.ShaFiniteness Filter

lemma marking_constants [NNData] [DiscKit] [NNTheory] [BertiniTheory]
    (X : AV) [X.Algebraic] :
    ∃ C : ℕ, ∀ (m L n : ℕ),
      ((n ≤ 1 ∧ m + C ≤ L) ∨ (n ≤ 2 ∧ (m+1) * C ≤ L)) →
      ∀ (p : Nat.Primes), (L+2)^C ≤ p.val →
      ∀ (e : Pad p),
        Good X e ∧ Robust X L e ∧ m * X.e < p.val ∧
        m + X.jetSlack + 2 + (n - 1) * (m * X.e + 1) + (X.e + 1) ≤ L := by
  have h : {p : Nat.Primes | ¬ ∀ e : Pad p, Good X e}.Finite := eventually_good X
  obtain ⟨B,hB⟩ := (h.image Subtype.val).bddAbove
  obtain ⟨D,hD⟩ := robust X
  let C := X.jetSlack + X.e + 4 + B + D
  refine ⟨C, ?_⟩
  intro m L n hL p hp e
  have degree : m + X.jetSlack + 2 + (n - 1) * (m * X.e + 1) + (X.e + 1) ≤ L := by
    rcases hL with ⟨hn,hL⟩|⟨hn,hL⟩
    · rw [Nat.sub_eq_zero_of_le hn, zero_mul]
      omega
    · have h₁ := Nat.mul_le_mul_right (m * X.e + 1) (show n - 1 ≤ 1 by omega)
      rw [one_mul] at h₁
      have h₂ := Nat.mul_le_mul_left m (show X.e + 1 ≤ C by omega)
      rw [mul_add, mul_one] at h₂
      rw [add_mul, one_mul] at hL
      omega
  refine ⟨?_, hD L p ?_ e, ?_, degree⟩
  · by_contra h
    have hb : p.val ≤ B := hB ⟨p, fun g => h (g e), rfl⟩
    have h₂ := (Nat.lt_two_pow_self (n := C)).trans_le
      (Nat.pow_le_pow_left (show 2 ≤ L+2 by omega) _)
    omega
  · exact (pow_lt_pow_right₀ (by omega) (show D < C by omega)).trans_le hp
  · apply lt_of_lt_of_le _ hp
    apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by omega) (show 2 ≤ C by omega))
    rw [sq]
    exact Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)

end SAV.Mark
