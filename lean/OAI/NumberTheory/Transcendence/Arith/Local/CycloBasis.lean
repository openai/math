module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.Analysis.Normed.Field.Ultra
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.RingTheory.Trace.Defs
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.Algebra.Polynomial.Taylor

/-!
# Cyclotomic powers in an unramified norm

At prime power level, we get the expected minimal polynomial
(over an extension still having p as uniformizer), trace
vanishing, and sharp bounds in the power basis. No completeness
required.
-/

public section

namespace IsPrimitiveRoot

open Polynomial

variable {K L : Type*} [NormedField K] [NormedField L] [IsUltrametricDist L] {ζ η : L}
variable {p n : ℕ} [hp : Fact p.Prime]

omit [IsUltrametricDist L] in
lemma norm_is_one (h : IsPrimitiveRoot ζ n) (hn : n ≠ 0) : ‖ζ‖ = 1 := by
  apply pow_left_inj₀ (norm_nonneg _) zero_le_one hn |>.mp
  rw [← norm_pow, h.pow_eq_one, one_pow, norm_one]

lemma ultra_sub_one_le [NeZero n] (h : IsPrimitiveRoot ζ n) (hη : η ^ n = 1) :
    ‖η - 1‖ ≤ ‖ζ - 1‖ := by
  obtain ⟨i,_,rfl⟩ := h.eq_pow_of_pow_eq_one hη
  rw [← geom_sum_mul, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
      (fun j _ => by rw [norm_pow, h.norm_is_one (NeZero.ne _), one_pow]))

theorem ultra_norm_sub_one_pow (h : IsPrimitiveRoot ζ (p ^ (n+1))) :
    ‖ζ - 1‖ ^ Nat.totient (p ^ (n+1)) = ‖(p : L)‖ := by
  classical
  rw [← eval_one_cyclotomic_prime_pow n, cyclotomic_eq_prod_X_sub_primitiveRoots h,
    eval_prod, norm_prod, ← h.card_primitiveRoots, ← Finset.prod_const]
  refine Finset.prod_congr rfl fun η hη => ?_
  rw [eval_sub, eval_X, eval_C, norm_sub_rev 1]
  have hη' := isPrimitiveRoot_of_mem_primitiveRoots hη
  exact le_antisymm (hη'.ultra_sub_one_le h.pow_eq_one) (h.ultra_sub_one_le hη'.pow_eq_one)

end IsPrimitiveRoot

namespace OAI.NumberTheory.Transcendence.Ultrametric

open Polynomial

variable {K L : Type*} [NormedField K] [NormedField L] [IsUltrametricDist L]
variable [NormedAlgebra K L]
variable {q : ℝ} (hq : 1 < q)
  (hd : ∀ x : K, x ≠ 0 → ∃ m : ℤ, ‖x‖ = q ^ m)

include hq hd

lemma discrete_scale_le {x y : K} (h : ‖x‖ < ‖y‖) :
    ‖x‖ * q ≤ ‖y‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  obtain ⟨a, ha⟩ := hd x hx
  obtain ⟨b, hb⟩ := hd y (norm_pos_iff.mp ((norm_nonneg _).trans_lt h))
  rw [ha,hb] at h ⊢
  rw [← zpow_add_one₀ (zero_lt_one.trans hq).ne', zpow_le_zpow_iff_right₀ hq]
  exact (zpow_lt_zpow_iff_right₀ hq).mp h

variable {π : L} {d : ℕ} (hd₀ : 0 < d) (he : ‖π‖^d = q⁻¹)
include hd₀ he

omit hd [IsUltrametricDist L] in
private lemma size (i : ℕ) (hi : i < d) :
    0 < ‖π‖ ∧ ‖π‖ < 1 ∧ q⁻¹ < ‖π‖ ^ i := by
  have hπ₀ : 0 < ‖π‖ := by
    apply lt_of_le_of_ne (norm_nonneg _)
    intro h
    apply (inv_pos.mpr (zero_lt_one.trans hq)).ne
    rw [← he, ← h, zero_pow hd₀.ne']
  have hπ₁ : ‖π‖ < 1 := by
    by_contra! h
    exact (inv_lt_one_of_one_lt₀ hq).not_ge (he ▸ one_le_pow₀ h)
  exact ⟨hπ₀,hπ₁,he ▸ pow_lt_pow_right_of_lt_one₀ hπ₀ hπ₁ hi⟩

omit [NormedAlgebra K L] [IsUltrametricDist L] in
private lemma apart (x y : K) (hx : x ≠ 0)
    {i j : ℕ} (hij : i < j) (hj : j < d) :
    ‖x‖ * ‖π‖^i ≠ ‖y‖ * ‖π‖^j := by
  obtain ⟨h₀,h₁,h₂⟩ := size hq hd₀ he j hj
  rcases lt_or_ge ‖x‖ ‖y‖ with h | h
  · refine ne_of_lt ((mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ h₀.le h₁.le)).trans_lt ?_)
    refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left h₂ ((norm_nonneg _).trans_lt h))
    rw [← div_eq_mul_inv, le_div_iff₀ (zero_lt_one.trans hq)]
    exact discrete_scale_le hq hd h
  · exact ne_of_gt (mul_lt_mul_of_le_of_lt_of_nonneg_of_pos h
      (pow_lt_pow_right_of_lt_one₀ h₀ h₁ hij) (pow_nonneg h₀.le _) (norm_pos_iff.mpr hx))

/-- A uniformizer root gives orthogonal powers. -/
lemma norm_term_le_norm_aeval (f : K[X]) (hf : f.natDegree < d) (i : ℕ) :
    ‖f.coeff i‖ * ‖π‖^i ≤ ‖aeval π f‖ := by
  rcases eq_or_ne (f.coeff i) 0 with hi | hi
  · simp [hi]
  have hii := mem_support_iff.mpr hi
  rw [aeval_def, eval₂_eq_sum, sum_def,
    IsUltrametricDist.norm_sum_eq_sup'_of_pairwise_ne ⟨i,hii⟩]
  · simp_rw [norm_mul, norm_algebraMap', norm_pow]
    exact Finset.le_sup' (f := fun j => ‖f.coeff j‖ * ‖π‖^j) hii
  · intro j hj k hk hjk
    simp only [norm_mul, norm_algebraMap', norm_pow]
    rcases hjk.lt_or_gt with h|h
    · exact apart hq hd hd₀ he _ _ (mem_support_iff.mp hj) h
        ((le_natDegree_of_mem_supp k hk).trans_lt hf)
    · exact (apart hq hd hd₀ he _ _ (mem_support_iff.mp hk) h
        ((le_natDegree_of_mem_supp j hj).trans_lt hf)).symm

lemma norm_coeff_lt (f : K[X]) (hf : f.natDegree < d) (i : ℕ) (hi : f.coeff i ≠ 0) :
    ‖f.coeff i‖ < ‖aeval π f‖ * q := by
  have hii := (le_natDegree_of_mem_supp i (mem_support_iff.mpr hi)).trans_lt hf
  rw [← div_lt_iff₀ (zero_lt_one.trans hq), div_eq_mul_inv]
  exact (mul_lt_mul_of_pos_left (size hq hd₀ he i hii).2.2 (norm_pos_iff.mpr hi)).trans_le
    (norm_term_le_norm_aeval hq hd hd₀ he f hf i)

end OAI.NumberTheory.Transcendence.Ultrametric

namespace IsPrimitiveRoot

open OAI.NumberTheory.Transcendence.Ultrametric Polynomial

variable {K L : Type*} [NormedField K] [NormedField L] [NormedAlgebra K L]
variable [IsUltrametricDist K] [IsUltrametricDist L]

private lemma exists_coeff_taylor (g : K[X]) (i : ℕ) :
    ∃ j, ‖(taylor (-1) g).coeff i‖ ≤ ‖g.coeff j‖ := by
  rw [taylor_coeff, eval_eq_sum_range]
  obtain ⟨j,_,hj⟩ := IsUltrametricDist.exists_norm_finsetSum_le
    (Finset.range ((hasseDeriv i g).natDegree + 1))
    (fun j => (hasseDeriv i g).coeff j * (-1)^j)
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one, hasseDeriv_coeff, norm_mul] at hj
  exact ⟨_, hj.trans (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _))⟩

variable {p n : ℕ} [hp : Fact p.Prime]
variable {ζ : L} (h : IsPrimitiveRoot ζ (p^(n+1)))
  (hpn : ‖(p : K)‖ = (p : ℝ)⁻¹)
  (hd : ∀ x : K, x ≠ 0 → ∃ m : ℤ, ‖x‖ = (p : ℝ)^m)

include h hpn hd

theorem ultra_norm_coeff_lt (f : K[X]) (hf : f.natDegree < Nat.totient (p^(n+1)))
    (i : ℕ) (hi : f.coeff i ≠ 0) :
    ‖f.coeff i‖ < ‖aeval ζ f‖ * p := by
  obtain ⟨j, hj⟩ := exists_coeff_taylor (taylor 1 f) i
  simp only [taylor_taylor, neg_add_cancel, taylor_zero] at hj
  have e : ‖ζ - 1‖^Nat.totient (p^(n+1)) = (p : ℝ)⁻¹ := by
    rw [h.ultra_norm_sub_one_pow, ← map_natCast (algebraMap K L), norm_algebraMap', hpn]
  refine hj.trans_lt ?_
  have ht := norm_coeff_lt (by exact_mod_cast hp.1.one_lt) hd
    (Nat.totient_pos.mpr (pow_pos hp.1.pos _)) e (taylor 1 f) (by rwa [natDegree_taylor]) j
    (norm_pos_iff.mp ((norm_pos_iff.mpr hi).trans_le hj))
  simpa [taylor_apply, aeval_comp] using ht

theorem ultra_norm_coeff_le_one (f : K[X]) (hf : f.natDegree < Nat.totient (p^(n+1)))
    (hf' : ‖aeval ζ f‖ ≤ 1) (i : ℕ) : ‖f.coeff i‖ ≤ 1 := by
  by_contra! hgt
  have hpn' : 1 < (p : ℝ) := by exact_mod_cast hp.1.one_lt
  apply (h.ultra_norm_coeff_lt hpn hd f hf i (norm_pos_iff.mp (zero_lt_one.trans hgt))).not_ge
  rw [← norm_one (α := K)] at hf' hgt
  exact (mul_le_mul_of_nonneg_right hf' (Nat.cast_nonneg _)).trans (discrete_scale_le hpn' hd hgt)

omit [IsUltrametricDist K] [IsUltrametricDist L] hpn hd in
private theorem cyclo_zero : aeval ζ (cyclotomic (p^(n+1)) K) = 0 := by
  rw [aeval_def, ← eval_map, map_cyclotomic]
  exact h.isRoot_cyclotomic (pow_pos hp.1.pos _)

theorem ultra_minpoly : minpoly K ζ = cyclotomic (p^(n+1)) K := by
  have he := cyclo_zero (K := K) h
  have hm := cyclotomic.monic (p^(n+1)) K
  have hm' := minpoly.monic (show IsIntegral K ζ from ⟨_,hm,he⟩)
  refine (eq_of_monic_of_dvd_of_natDegree_le hm' hm (minpoly.dvd _ _ he) ?_).symm
  rw [natDegree_cyclotomic]
  by_contra! hb
  have := h.ultra_norm_coeff_lt hpn hd _ hb _ (hm'.coeff_natDegree ▸ one_ne_zero)
  simp [hm'.coeff_natDegree, minpoly.aeval] at this
  exact this.not_ge zero_le_one

open IntermediateField

theorem ultra_exists_aeval (x : L) (hx : x ∈ K⟮ζ⟯) :
    ∃ f : K[X], f.natDegree < Nat.totient (p^(n+1)) ∧ aeval ζ f = x := by
  have hi : IsIntegral K ζ := ⟨_,cyclotomic.monic .., cyclo_zero h⟩
  obtain ⟨f,hf,he⟩ := (adjoin.powerBasis hi).exists_eq_aeval ⟨x,hx⟩
  rw [adjoin.powerBasis_dim, h.ultra_minpoly hpn hd, natDegree_cyclotomic] at hf
  rw [adjoin.powerBasis_gen] at he
  have := congrArg (K⟮ζ⟯.val) he.symm
  rw [← aeval_algHom_apply] at this
  exact ⟨f,hf,this⟩

variable [FiniteDimensional K L]

theorem ultra_trace (hn : 0 < n) : Algebra.trace K L ζ = 0 := by
  have hpos := Nat.totient_pos.mpr (pow_pos hp.1.pos (n+1))
  suffices hs : (cyclotomic (p^(n+1)) K).nextCoeff = 0 by
    rw [trace_eq_finrank_mul_minpoly_nextCoeff, h.ultra_minpoly hpn hd, hs, neg_zero, mul_zero]
  rw [nextCoeff_of_natDegree_pos (by rwa [natDegree_cyclotomic]),
    natDegree_cyclotomic, cyclotomic_prime_pow_eq_geom_sum hp.1, finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i _
  rw [← pow_mul, coeff_X_pow, ite_eq_right]
  intro he
  have hd₁ : p^n ∣ (p^(n+1)).totient := Nat.totient_prime_pow_succ hp.1 _ ▸ dvd_mul_right _ _
  have hd₂ : p^n ∣ (p^(n+1)).totient - 1 := he.symm ▸ dvd_mul_right _ _
  have := Nat.dvd_sub hd₁ hd₂
  rw [Nat.sub_sub_self hpos, Nat.dvd_one] at this
  exact (one_lt_pow₀ hp.1.one_lt hn.ne').ne' this

theorem ultra_trace_pow (i : ℕ) (hi : ¬ p^n ∣ i) : Algebra.trace K L (ζ ^ i) = 0 := by
  obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow hp.1).mp
    (orderOf_dvd_of_pow_eq_one (show (ζ ^ i) ^ (p^(n+1)) = 1 by
      rw [pow_right_comm, h.pow_eq_one, one_pow]))
  have hk' : 1 < k := by
    by_contra! hle
    apply hi
    refine Nat.dvd_of_mul_dvd_mul_right hp.1.pos ?_
    rw [← pow_succ]
    apply h.dvd_of_pow_eq_one
    rw [pow_mul, ← orderOf_dvd_iff_pow_eq_one, hk]
    exact (pow_dvd_pow p hle).trans (by simp)
  have h' := IsPrimitiveRoot.orderOf (ζ ^ i)
  rw [hk] at h'
  cases k with
  | zero => omega
  | succ k => exact ultra_trace h' hpn hd (by omega)

end IsPrimitiveRoot
