module

public import OAI.NumberTheory.RankCircuits.EC.Postage

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC
open Real


namespace Base

variable (E : Base)

/-- A denominator clearing up to n units of reserve. -/
def purge (n : ℕ) : ℕ := (∏ p ∈ E.bad, p.val ^ 2)^n

theorem purge_pos (n) : 0 < E.purge n :=
  pow_pos (Finset.prod_pos (fun p _ => pow_pos p.prop.pos _)) _

def apron (n : ℕ) : ℝ := log (E.purge n) + n

theorem purge_log_nonneg (n) : 0 ≤ log (E.purge n) :=
  log_nonneg (by exact_mod_cast E.purge_pos n)

theorem apron_nonneg (n) : 0 ≤ E.apron n :=
  add_nonneg (E.purge_log_nonneg _) (Nat.cast_nonneg _)

theorem purge_log (n) : log (E.purge n) = n * log (E.purge 1) := by
  rw [purge,purge,pow_one,Nat.cast_pow,log_pow]

theorem apron_eq (n) : E.apron n = n * E.apron 1 := by
  rw [apron,purge_log,apron,Nat.cast_one]; ring

theorem norm_purge (n : ℕ) (p : Nat.Primes) :
    ‖(E.purge n : Cp p)‖ =
      exp (-(n * if p ∈ E.bad then 2*log p.val else 0)) := by
  classical
  rw [purge,Nat.cast_pow,norm_pow,← mul_neg,exp_nat_mul]
  congr 1
  have e (q : Nat.Primes) : ‖(q.val : Cp p)^2‖ =
      if q = p then exp (-(2*log q.val)) else 1 := by
    rw [norm_pow]; split
    · subst q
      rw [cp_norm_p,exp_neg,two_mul,exp_add,exp_log (by exact_mod_cast p.prop.pos),← sq,inv_pow]
    · rename_i h
      rw [cp_norm_nat_unit.mpr (by
        rw [Nat.prime_dvd_prime_iff_eq p.prop q.prop]
        exact fun he => h (Subtype.ext he.symm)),one_pow]
  simp only [Nat.cast_prod,Nat.cast_pow,norm_prod,e,Finset.prod_ite_eq']
  split <;> simp

theorem purge_coprime (n) {p : Nat.Primes} (hp : p ∉ E.bad) :
    p.val.Coprime (E.purge n) := by
  rw [p.prop.coprime_iff_not_dvd, ← cp_norm_nat_unit,norm_purge,ite_eq_right hp]
  simp

end Base

namespace Job

variable {E : Env} (J : Job E)

def floatCost (n : ℕ) (t : ℝ) : Divisor J.K := Divisor.arch t + n • J.reserve

theorem floatCost_mono {n m} {t s} (h : n ≤ m) (g : t ≤ s) :
    J.floatCost n t ≤ J.floatCost m s :=
  add_le_add (Divisor.arch_mono g) (nsmul_le_nsmul_left J.reserve_nonneg h)

theorem floatCost_arch (n) (t) (σ : Arch J.K) :
    J.floatCost n t (.arch σ) = t+n := by simp [floatCost, reserve_arch, nsmul_eq_mul]

theorem floatCost_fin (n) (t) {p} (σ : FinEmb J.K p) :
    J.floatCost n t (.fin ⟨p,σ⟩) = n * if p ∈ E.bad then 2*log p.val else 0 := by
  simp [floatCost,reserve_fin,nsmul_eq_mul]

@[simp] theorem floatCost_zero : J.floatCost 0 0 = 0 := by simp [floatCost]

theorem floatCost_add (n t m s) :
    J.floatCost (n+m) (t+s) = J.floatCost n t + J.floatCost m s := by
  unfold floatCost
  rw [map_add, add_smul, add_add_add_comm]

theorem floatCost_purge {n t x} (h : (J.floatCost n t).Cost x) :
    IsIntegral ℤ ((E.purge n : J.K) * x) := by
  refine integral_of_fin fun p σ => ?_
  have w := h (.fin ⟨p,σ⟩)
  rw [map_mul,norm_mul,map_natCast,E.norm_purge,← J.floatCost_fin n t σ]
  apply (mul_le_mul_of_nonneg_left (show ‖σ x‖ ≤ _ from w) (exp_pos _).le).trans
  rw [← exp_add, neg_add_cancel, exp_zero]

end Job
end OAI.NumberTheory.RankCircuits.EC
