module

public import OAI.NumberTheory.Transcendence.Modularity.Residual.Basic

/-!
# Reduction of signs and roots of unity

Auxiliary for patching and raising signal extraction.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity

open Arith Arith.Local
open Nat (Primes)
open IsLocalRing

variable {p : Primes} {x y : ℂ}

namespace Close

lemma of_sq (h : Close p (x ^ 2) (y ^ 2)) : Close p x y ∨ Close p x (-y) := by
  rw [Close, sq_sub_sq, map_mul] at h
  rw [Close, Close, sub_neg_eq_add]
  by_contra! h'
  exact h.not_ge (one_le_mul_of_one_le_of_one_le h'.2 h'.1)

lemma exists_sqrt (h : Close p x (y ^ 2)) : ∃ z : ℂ, z ^ 2 = x ∧ Close p z y := by
  obtain ⟨z, rfl⟩ := IsAlgClosed.exists_pow_nat_eq x (by decide : 0 < 2)
  rcases h.of_sq with h | h
  · exact ⟨_, rfl, h⟩
  · exact ⟨-z, neg_sq _, (neg_neg y) ▸ h.neg⟩

lemma one_neg_one : Close p 1 (-1) ↔ p.val = 2 := by
  rw [(Red.one p).close_iff (Red.one p).neg, eq_neg_iff_add_eq_zero, one_add_one_eq_two,
    ← Nat.cast_two, ZMod.natCast_eq_zero_iff]
  exact ⟨fun h => (Nat.prime_two.eq_one_or_self_of_dvd _ h).resolve_left p.prop.ne_one,
    fun h => dvd_of_eq h⟩

lemma sign_neg {s : ℤ} (hs : s ^ 2 = 1) :
    Close p s (-s : ℂ) ↔ p.val = 2 := by
  rcases sq_eq_one_iff.mp hs with rfl | rfl
  · rw [Int.cast_one, one_neg_one]
  · rw [Int.cast_neg, Int.cast_one, neg_neg, ← one_neg_one]
    exact ⟨symm, symm⟩

lemma unique_sign (hp : p.val ≠ 2) {s : ℤ} (hs : s ^ 2 = 1)
    (hx : Close p x s) (hy : Close p y s) (h : x ^ 2 = y ^ 2) : x = y := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with e | rfl
  · exact e
  · exact (hp ((sign_neg hs).mp (hx.symm.trans hy.neg))).elim

lemma of_sq_two (hp : p.val = 2) (h : Close p (x ^ 2) (y ^ 2))
    (hy : Integral p y) : Close p x y := by
  rcases h.of_sq with h | h
  · exact h
  · apply h.trans
    simpa using (one_neg_one.mpr hp).symm.mul_right hy

end Close

lemma Integral.of_pow {n : ℕ} (hn : n ≠ 0)
    (h : Integral p (x ^ n)) : Integral p x := by
  rw [Integral, map_pow, pow_le_one_iff_of_nonneg ((pnorm p).nonneg _) hn] at h
  exact h

namespace Red

lemma of_pow_prime_pow {n : ℕ} {a : ZMod p}
    (h : Red p (x ^ (p.val ^ n)) a) : Red p x a := by
  obtain ⟨u, rfl⟩ := (Integral.of_pow (pow_ne_zero _ p.prop.ne_zero) h.integral).exists_oToC
  rw [← map_pow, oToC_iff, map_pow] at h
  rw [oToC_iff, ← sub_eq_zero]
  apply eq_zero_of_pow_eq_zero (n := p.val ^ n)
  rw [sub_pow_char_pow, h, ← map_pow, ZMod.pow_card_pow, sub_self]

lemma of_prime_pow {n : ℕ} (h : x ^ (p.val ^ n) = 1) : Red p x 1 :=
  of_pow_prime_pow (n := n) (by rw [h]; exact one p)

lemma of_prime (h : x ^ p.val = 1) : Red p x 1 :=
  of_prime_pow (n := 1) (by rwa [pow_one])

end Red

end OAI.NumberTheory.Transcendence.Modularity
