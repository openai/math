module


public import Mathlib.Data.Nat.Factorization.Basic

/-!
# Abstract recurrence for composite-index Hecke operators
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)



namespace Euler

variable {R : Type*} [CommRing R] (t z : Primes → R)

def factor (q : Primes) : ℕ → R
  | 0 => 1
  | 1 => t q
  | r+2 => t q * factor q (r+1) - z q * factor q r

/-- Multiplicative sequence with local generating functions
`(1 - t q X + z q X^2)⁻¹`. Value 0 at 0 (convention). -/
def term (n : ℕ) : R :=
  if n = 0 then 0 else n.factorization.prod
    (fun p r => if h : Nat.Prime p then factor t z ⟨p,h⟩ r else 1)

@[simp] lemma term_zero : term t z 0 = 0 := by simp [term]

@[simp] lemma term_one : term t z 1 = 1 := by simp [term]

lemma term_mul {m n : ℕ} (c : m.Coprime n) :
    term t z (m*n) = term t z m * term t z n := by
  by_cases hm : m = 0
  · simp [hm]
  by_cases hn : n = 0
  · simp [hn]
  simp only [term,ite_eq_right hm,ite_eq_right hn,ite_eq_right (mul_ne_zero hm hn),
    Nat.factorization_mul_of_coprime c]
  exact Finsupp.prod_add_index_of_disjoint c.disjoint_primeFactors _

variable (q : Primes)

lemma term_prime_pow (r : ℕ) :
    term t z (q.val ^ r) = factor t z q r := by
  rw [term,ite_eq_right (pow_ne_zero _ q.property.ne_zero),q.property.factorization_pow,
    Finsupp.prod_single_index]
  · simp [q.property]
  · simp [q.property,factor]

@[simp] lemma term_prime : term t z q.val = t q := by
  simpa [factor] using term_prime_pow t z q 1

lemma term_prime_mix (n : ℕ) :
    term t z (q.val * (q.val * n)) =
      t q * term t z (q.val * n) - z q * term t z n := by
  by_cases hn : n = 0
  · simp [hn]
  obtain ⟨r,m,c,rfl⟩ : ∃ r m : ℕ, q.val.Coprime m ∧ q.val ^ r * m = n :=
    ⟨_,_,q.property.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl q.property hn),
      Nat.ordProj_mul_ordCompl_eq_self n q.val⟩
  have e (k : ℕ) : q.val * (q.val ^ k * m) = q.val ^ (k+1) * m := by
    rw [pow_succ',mul_assoc]
  rw [e r,e (r+1),term_mul _ _ (c.pow_left _),term_mul _ _ (c.pow_left _),
    term_mul _ _ (c.pow_left _), term_prime_pow, term_prime_pow, term_prime_pow,
    factor, sub_mul, mul_assoc, mul_assoc]

lemma term_prime_mul (n : ℕ) :
    term t z (q.val * n) =
      t q * term t z n - if q.val ∣ n then z q * term t z (n / q.val) else 0 := by
  split
  · next h =>
      obtain ⟨m,rfl⟩ := h
      rw [Nat.mul_div_cancel_left _ q.property.pos]
      exact term_prime_mix ..
  · next h =>
      rw [term_mul _ _ (q.property.coprime_iff_not_dvd.mpr h), term_prime, sub_zero]

@[elab_as_elim]
lemma induction {P : ℕ → Prop} (n : ℕ)
    (zero : P 0) (one : P 1)
    (step : ∀ (q : Primes) (n : ℕ), n ≠ 0 → P n →
      (q.val ∣ n → P (n / q.val)) → P (q.val*n)) : P n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases eq_or_ne n 0 with rfl|hn
    · exact zero
    rcases eq_or_ne n 1 with rfl|h
    · exact one
    obtain ⟨q,p,m,rfl⟩ := Nat.exists_prime_and_dvd h
    have hm := (mul_ne_zero_iff.mp hn).2
    have lt : m < q * m := by
      simpa using Nat.mul_lt_mul_of_pos_right p.one_lt (Nat.pos_of_ne_zero hm)
    exact step ⟨q,p⟩ m hm (ih _ lt) (fun _ => ih _ (lt_of_le_of_lt (Nat.div_le_self ..) lt))

end Euler

end OAI.NumberTheory.RankCircuits.XL.Auto
