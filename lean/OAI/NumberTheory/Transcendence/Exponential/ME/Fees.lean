module

public import OAI.NumberTheory.Transcendence.Exponential.ME.Blocks
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! # Universal denominators

The p-valuation of n! is bounded by gain + fee, where gain is
the block-divisibility saving and the remaining fee is of size
O(n/p² + min(1,n/p)).

In products with up to r factors, at total order n, we charge
O(n/p² + min(r,n/p)). The second term reflects the loss of at
most one block per factor, while the first covers higher powers
and bad primes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.ME.Modular.Den

def fee (p r n : ℕ) := (9*n)/p^2 + min r (n/p)

lemma fee_add (p r s n k : ℕ) :
    fee p r n + fee p s k ≤ fee p (r+s) (n+k) := by
  unfold fee
  rw [Nat.mul_add]
  have h₁ : n/p + k/p ≤ (n+k)/p := Nat.div_add_div_le_add_div
  have h₂ : (9*n)/p^2 + (9*k)/p^2 ≤ (9*n+9*k)/p^2 := Nat.div_add_div_le_add_div
  omega

lemma covers {p : ℕ} (hp : p.Prime) (n : ℕ) :
    padicValNat p n.factorial ≤ fee p 1 n + gain p n := by
  let : Fact p.Prime := ⟨hp⟩
  have hp2 := Nat.pow_pos hp.pos (n := 2)
  unfold fee gain
  split
  · have recu (m : ℕ) :
        padicValNat p m.factorial = padicValNat p (m/p).factorial + m/p :=
      (padicValNat_mul_div_factorial m).symm.trans (padicValNat_factorial_mul _)
    rw [recu n, recu (n/p), Nat.div_div_eq_div_mul, ← pow_two]
    have h := padicValNat_factorial_le p (n/p^2)
    have h' : 2*(n/p^2) ≤ (9*n)/p^2 := by
      rw [Nat.le_div_iff_mul_le hp2, Nat.mul_assoc]
      have := Nat.div_mul_le_self n (p^2)
      omega
    omega
  · have h := padicValNat_factorial_le p n
    have h' : n ≤ (9*n)/p^2 := by
      rw [Nat.le_div_iff_mul_le hp2, Nat.mul_comm 9]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : p ≤ 3) 2)
    rw [Nat.add_zero]
    exact (h.trans h').trans (Nat.le_add_right _ _)

def primes (n : ℕ) := (Finset.range (9*n+1)).filter Nat.Prime

lemma mem_primes {n p : ℕ} : p ∈ primes n ↔ p ≤ 9*n ∧ p.Prime := by
  simp [primes]

def bill (r n : ℕ) := ∏ p ∈ primes n, p ^ fee p r n

lemma fee_dvd {p : ℕ} (hp : p.Prime) (r n : ℕ) : p ^ fee p r n ∣ bill r n := by
  by_cases h : p ≤ 9*n
  · exact Finset.dvd_prod_of_mem _ (mem_primes.mpr ⟨h,hp⟩)
  · have h₂ := Nat.le_mul_of_pos_right p hp.pos
    simp [fee, pow_two, Nat.div_eq_of_lt (by omega : 9*n < p*p),
      Nat.div_eq_of_lt (by omega : n < p)]

lemma bill_add (r s n k : ℕ) : bill r n * bill s k ∣ bill (r+s) (n+k) := by
  have aux {i j} (h : j ≤ n+k) :
      bill i j ∣ ∏ p ∈ primes (n+k), p ^ fee p i j :=
    Finset.prod_dvd_prod_of_subset _ _ _ fun p hp =>
      let ⟨hle,hp'⟩ := mem_primes.mp hp
      mem_primes.mpr ⟨by omega, hp'⟩
  refine dvd_trans (Nat.mul_dvd_mul (aux (by omega)) (aux (by omega))) ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun p _ => ?_
  rw [← pow_add]
  exact pow_dvd_pow _ (fee_add ..)

/-- Common denominator, including input denominators m and factors of 6. -/
def den (m r n : ℕ) := m^r * 6^n * bill r n

lemma den_pos {m : ℕ} (hm : 0 < m) (r n : ℕ) : 0 < den m r n :=
  Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hm) (Nat.pow_pos (by decide)))
    (Nat.pos_of_ne_zero <| Finset.prod_ne_zero_iff.mpr
      fun _ h => (Nat.pow_pos (mem_primes.mp h).2.pos).ne')

lemma den_add (m r s n k : ℕ) :
    den m r n * den m s k ∣ den m (r+s) (n+k) := by
  unfold den
  rw [mul_mul_mul_comm, mul_mul_mul_comm (m^r), ← pow_add, ← pow_add]
  exact Nat.mul_dvd_mul dvd_rfl (bill_add ..)

lemma den_mono {m r s n : ℕ} (h : r ≤ s) : den m r n ∣ den m s n := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
  exact dvd_trans (dvd_mul_right ..) (den_add m r t n 0)

end OAI.NumberTheory.Transcendence.Exponential.ME.Modular.Den
