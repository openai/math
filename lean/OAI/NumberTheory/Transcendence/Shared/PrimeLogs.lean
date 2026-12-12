module

public import OAI.NumberTheory.Transcendence.Shared.TatePeriod
public import OAI.NumberTheory.Transcendence.Shared.Logs
import Mathlib.RingTheory.Localization.Module
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! Rational independence by exponentiation. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence

open Complex

variable {ι : Type*} {ℓ : ι → ℂ}


theorem linearIndependent_tatePeriod_iff :
    LinearIndependent ℚ (fun i : Option ι => i.elim tatePeriod ℓ) ↔
    ∀ (n : ι → ℤ) (s : Finset ι), ∏ i ∈ s, exp (ℓ i) ^ n i = 1 → ∀ i ∈ s, n i = 0 := by
  classical
  rw [← LinearIndependent.iff_fractionRing ℤ ℚ]
  constructor
  · intro h n s he i hi
    simp only [← exp_int_mul, ← exp_sum] at he
    obtain ⟨z,hz⟩ := exp_eq_one_iff.mp he
    exact linearIndependent_iff'.mp h (Finset.insertNone s) (fun o => o.elim (-z) n)
      (by simp [Finset.sum_insertNone, hz, tatePeriod]) (some i) (by simpa)
  intro h
  rw [linearIndependent_iff'']
  intro s n hns he
  have sub : s ⊆ Finset.insertNone (Finset.eraseNone s) := by
    rw [Finset.insertNone_eraseNone]
    exact Finset.subset_insert ..
  rw [Finset.sum_subset sub (by intro i _ hi; rw [hns i hi, zero_smul]),
    Finset.sum_insertNone] at he
  simp only [Option.elim_none, Option.elim_some, zsmul_eq_mul] at he
  have hz := h (fun i => n (some i)) (Finset.eraseNone s)
    (by simpa [exp_add, exp_sum, exp_int_mul] using congrArg exp he)
  rintro (_ | i)
  · rw [Finset.sum_eq_zero (by intro i hi; simp [hz i hi])] at he
    simpa using he
  by_cases hi : some i ∈ s
  · exact hz i (by simpa)
  exact hns _ hi


/-- Natural logarithm of a prime. -/
def primeLog (p : Nat.Primes) : ℂ := ↑(Real.log (p.val : ℝ))

@[simp] theorem exp_primeLog (p : Nat.Primes) : exp (primeLog p) = p.val := by
  rw [primeLog, ← ofReal_exp, Real.exp_log (by exact_mod_cast p.prop.pos)]
  norm_cast

theorem primeLog_mem_logSpace (p : Nat.Primes) : primeLog p ∈ logSpace := by
  simp

private theorem vp_prod (p : Nat.Primes) (s : Finset ι) (a : ι → ℚ) (ha : ∀ i, a i ≠ 0) :
    padicValRat p (∏ i ∈ s, a i) = ∑ i ∈ s, padicValRat p (a i) := by
  classical
  let : Fact (Nat.Prime p.val) := ⟨p.prop⟩
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, padicValRat.mul (ha i)
      (Finset.prod_ne_zero_iff.mpr fun j _ => ha j), ih]

theorem prime_mult_independent (n : Nat.Primes → ℤ) (s : Finset Nat.Primes)
    (h : ∏ p ∈ s, (p.val : ℂ) ^ n p = 1) : ∀ p ∈ s, n p = 0 := by
  have h' : ∏ p ∈ s, (p.val : ℚ) ^ n p = 1 := by
    apply Rat.cast_injective (α := ℂ)
    push_cast
    exact h
  intro p hp
  let : Fact (Nat.Prime p.val) := ⟨p.prop⟩
  have := congrArg (padicValRat p.val) h'
  rw [vp_prod p s _ (fun q => zpow_ne_zero _ (by exact_mod_cast q.prop.ne_zero)),
    padicValRat.one] at this
  simp only [padicValRat.zpow] at this

  rw [Finset.sum_eq_single_of_mem p hp, padicValRat.self p.prop.one_lt, mul_one] at this
  · exact this
  · intro q _ hq
    let : Fact (Nat.Prime q.val) := ⟨q.prop⟩
    have ne : p.val ≠ q.val := mt Subtype.ext hq.symm
    simp [padicValNat_primes ne]

theorem linearIndependent_tatePeriod_primeLog :
    LinearIndependent ℚ (fun i : Option Nat.Primes => i.elim tatePeriod primeLog) := by
  rw [linearIndependent_tatePeriod_iff]
  simp only [exp_primeLog]
  exact prime_mult_independent

end OAI.NumberTheory.Transcendence
