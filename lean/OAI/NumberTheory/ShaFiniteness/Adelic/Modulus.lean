module

public import OAI.NumberTheory.RankCircuits.Place.Divisor

/-!
# A finite modulus
-/

@[expose] public section

noncomputable section

open OAI.NumberTheory.RankCircuits Real Module

namespace OAI.NumberTheory.ShaFiniteness

open Divisor

variable (K : Type*) [Field K] [NumberField K]
variable (S : Finset Nat.Primes) (n : Nat.Primes → ℕ)

/-- Log integral modulus as a divisor. -/
def modulus : Divisor K :=
  ∑ p ∈ S, n p • (arch (log p.val) - prin (p.val : K))

theorem modulus_deg :
    (modulus K S n).deg = ∑ p ∈ S, n p * log p.val := by
  simp only [modulus, deg_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← degree_apply, map_nsmul, degree_apply, deg_sub, deg_arch, deg_prin, sub_zero, nsmul_eq_mul]

theorem modulus_arch (σ : Arch K) :
    modulus K S n (.arch σ) = 0 := by
  simp [modulus, prin_apply]

theorem modulus_fin {p : Nat.Primes} (e : FinEmb K p) :
    modulus K S n (.fin ⟨p,e⟩) = if p ∈ S then n p * log p.val else 0 := by
  simp only [modulus, Divisor.sum_apply, nsmul_apply, Divisor.sub_apply, arch_fin,
    prin_apply, Place.fin_abs,
    map_natCast, zero_sub, nsmul_eq_mul]
  have h (q : Nat.Primes) :
      ↑(n q) * (-log ‖(q.val : Cp p)‖) = if q = p then n p * log p.val else 0 := by
    split
    · subst q
      rw [cp_norm_p, log_inv, neg_neg]
    · rename_i hn
      rw [cp_norm_nat_unit.mpr, log_one, neg_zero, mul_zero]
      intro hd
      exact hn (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.property q.property).mp hd).symm)
  simp_rw [h]
  simp

end OAI.NumberTheory.ShaFiniteness
