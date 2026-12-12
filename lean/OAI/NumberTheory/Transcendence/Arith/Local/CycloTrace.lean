module

public import OAI.NumberTheory.Transcendence.Arith.Local.CycloBasis
public import Mathlib.FieldTheory.NormalizedTrace

/-!
# Normalized trace of bounded cyclotomic elements

In the unramified case the power basis is integral, and normalized
trace on the powers gives elementary estimates for use in Tate theory.
-/

public section

namespace IsPrimitiveRoot

open Polynomial IntermediateField Algebra

variable {K L : Type*} [NormedField K] [NormedField L] [NormedAlgebra K L]
variable [IsUltrametricDist K] [IsUltrametricDist L]
variable {p n : ℕ} [hp : Fact p.Prime]
variable {ζ : L} (h : IsPrimitiveRoot ζ (p^(n+1)))
  (hpn : ‖(p : K)‖ = (p : ℝ)⁻¹)
  (hd : ∀ x : K, x ≠ 0 → ∃ m : ℤ, ‖x‖ = (p : ℝ)^m)

include hpn hd

include h in
theorem ultra_finrank_adjoin :
    Module.finrank K K⟮ζ⟯ = Nat.totient (p^(n+1)) := by
  rw [IntermediateField.adjoin.finrank
      ((h.isIntegral (pow_pos hp.1.pos _)).tower_top (A := K)),
    h.ultra_minpoly hpn hd, natDegree_cyclotomic]

include h in
theorem ultra_finrank (gen : K⟮ζ⟯ = ⊤) :
    Module.finrank K L = Nat.totient (p^(n+1)) := by
  rw [← h.ultra_finrank_adjoin hpn hd, gen]
  rw [IntermediateField.finrank_top']

variable [CharZero K] [FiniteDimensional K L]

private lemma trace_sub_one {x : L} (hx : x^p = 1) :
    ‖normalizedTrace K L x - 1‖ ≤ (p : ℝ)⁻¹ := by
  obtain rfl|hne := eq_or_ne x 1
  · rw [← map_one (algebraMap K L), normalizedTrace_algebraMap_apply_eq_self, sub_self, norm_zero]
    exact inv_nonneg.mpr (Nat.cast_nonneg _)
  have hr : IsPrimitiveRoot x (p^(0+1)) := by
    rw [pow_one, ← orderOf_eq_prime hx hne]
    exact IsPrimitiveRoot.orderOf x
  rw [normalizedTrace_minpoly, hr.ultra_minpoly hpn hd, pow_one,
    nextCoeff_of_natDegree_pos (by
      rw [natDegree_cyclotomic]; exact Nat.totient_pos.mpr hp.1.pos),
    natDegree_cyclotomic, Nat.totient_prime hp.1,
    cyclotomic_prime, finsetSum_coeff]
  have hp1 := hp.1.one_lt
  simp only [coeff_X_pow, Finset.sum_ite_eq,
    Finset.mem_range, show p - 1 - 1 < p by omega, ↓reduceIte]
  have hsmall : ‖(p : K)‖ < ‖(-1 : K)‖ := by
    rw [norm_neg, norm_one, hpn]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp1)
  have hn : ‖(p : K) - 1‖ = 1 := by
    rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hsmall.ne,
      max_eq_right hsmall.le, norm_neg, norm_one]
  rw [Nat.cast_sub hp1.le, Nat.cast_one, smul_eq_mul]
  apply le_of_eq
  have hn' : (p : K)-1 ≠ 0 := norm_pos_iff.mp (by rw [hn]; exact zero_lt_one)
  rw [inv_mul_eq_div, div_sub_one hn', show -1 - ((p : K)-1) = -p by abel,
    norm_div, hn, div_one, norm_neg, hpn]

include h

omit hp hpn hd [IsUltrametricDist L] in
private lemma tame {i : ℕ} (hi : p^n ∣ i) : (ζ^i)^p = 1 := by
  obtain ⟨k,rfl⟩ := hi
  rw [pow_mul, pow_right_comm _ k p, ← pow_mul ζ, ← pow_succ, h.pow_eq_one, one_pow]

private lemma wild {i : ℕ} (hi : ¬ p^n ∣ i) :
    normalizedTrace K L (ζ^i) = 0 := by
  rw [normalizedTrace_eq_of_finiteDimensional_apply,
    h.ultra_trace_pow hpn hd i hi, smul_zero]

private lemma from_powers (z : L) (c : ℝ) (hc : 0 ≤ c)
    (hbase : ∀ i : ℕ, ‖normalizedTrace K L (ζ^i * z)‖ ≤ c)
    (y : L) (hy : y ∈ K⟮ζ⟯) (hy' : ‖y‖ ≤ 1) :
    ‖normalizedTrace K L (y*z)‖ ≤ c := by
  obtain ⟨f,hf,rfl⟩ := h.ultra_exists_aeval hpn hd y hy
  rw [aeval_def, eval₂_eq_sum, sum_def, Finset.sum_mul, map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hc (fun i _ => ?_)
  rw [mul_assoc, ← Algebra.smul_def, map_smul, smul_eq_mul, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (h.ultra_norm_coeff_le_one hpn hd f hf hy' i)).trans (hbase i)

theorem ultra_normalizedTrace_le_one
    (x : L) (hx : x ∈ K⟮ζ⟯) (hx' : ‖x‖ ≤ 1) :
    ‖normalizedTrace K L x‖ ≤ 1 := by
  rw [← mul_one x]
  refine from_powers h hpn hd 1 1 zero_le_one (fun i => ?_) x hx hx'
  rw [mul_one]
  by_cases hi : p^n ∣ i
  · rw [← sub_add_cancel (normalizedTrace K L _) 1]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (norm_one.le))
    exact (trace_sub_one hpn hd (tame h hi)).trans
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.1.one_lt)).le
  · rw [wild h hpn hd hi, norm_zero]
    exact zero_le_one

theorem ultra_normalizedTrace_le_inv
    (x : L) (hx : x ∈ K⟮ζ⟯) (hx' : ‖x‖ ≤ ‖ζ^(p^n) - 1‖) :
    ‖normalizedTrace K L x‖ ≤ (p : ℝ)⁻¹ := by
  have hp : 0 ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  rcases eq_or_ne x 0 with rfl|hx₀
  · rwa [map_zero, norm_zero]
  have hpos := (norm_pos_iff.mpr hx₀).trans_le hx'
  rw [← div_mul_cancel₀ x (norm_pos_iff.mp hpos)]
  refine from_powers h hpn hd _ _ hp ?_ _ (div_mem hx
    (sub_mem (pow_mem (mem_adjoin_simple_self K _) _) (one_mem _)))
    (by rwa [norm_div, div_le_one hpos])
  intro i
  rw [mul_sub, mul_one, ← pow_add, map_sub]
  by_cases hi : p^n ∣ i
  · rw [← sub_sub_sub_cancel_right _ _ 1, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
    rw [norm_neg]
    exact max_le (trace_sub_one hpn hd (tame h (dvd_add hi dvd_rfl)))
      (trace_sub_one hpn hd (tame h hi))
  · rw [wild h hpn hd hi, wild h hpn hd (by simpa using hi), sub_self, norm_zero]
    exact hp

end IsPrimitiveRoot
