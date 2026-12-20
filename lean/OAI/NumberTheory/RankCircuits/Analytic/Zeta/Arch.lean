module

public import OAI.NumberTheory.RankCircuits.Analytic.Zeta.BasicMoment
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.PSeries

/-! Archimedean term and harmonic-number moments. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Zeta


open Real Filter

def arch_piece (k n : ℕ) (x : ℝ) :=
  (1-x^(k*(n+1)+1))/((n+1)*(k*(n+1)+1 : ℝ))

def arch_series (k : ℕ) (x : ℝ) := ∑' n, arch_piece k n x

def arch (k : ℕ) (x : ℝ) :=
  k * (1-x+x*log x) - arch_series k x

private def H (m : ℕ) := ∑ n ∈ Finset.range m, (n+1 : ℝ)⁻¹

private lemma H_succ (m) : H (m+1) = H m + (m+1 : ℝ)⁻¹ := Finset.sum_range_succ _ _

private lemma telescope (f : ℕ → ℝ) (h : ∀ n, f (n+1) ≤ f n)
    (ht : Tendsto f atTop (nhds 0)) :
    HasSum (fun n ↦ f n - f (n+1)) (f 0) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ sub_nonneg.mpr (h n))]
  simp_rw [Finset.sum_range_sub']
  simpa using ht.const_sub (f 0)

private lemma diffs (m : ℕ) :
    HasSum (fun n : ℕ ↦ (n+1 : ℝ)⁻¹ - (n+m+1 : ℝ)⁻¹) (H m) := by
  induction m with
  | zero => simp [H]
  | succ m ih =>
    have ht : Tendsto (fun n : ℕ ↦ (n+m+1 : ℝ)⁻¹) atTop (nhds 0) := by
      simpa [Function.comp_def] using
        tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) |>.comp (tendsto_add_atTop_nat m)
    have h := telescope _ (fun n ↦ by gcongr; omega) ht
    simp only [Nat.cast_zero, zero_add] at h
    rw [H_succ]
    refine (ih.add h).congr_fun (fun n ↦ ?_)
    push_cast
    ring_nf

open Moments

private lemma sqsum : Summable (fun n : ℕ ↦ 1/(n+1:ℝ)^2) := by
  simpa [Function.comp_def] using
    (summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).comp_injective Nat.succ_injective

lemma arch_piece_bound {k : ℕ} (hk : 0 < k) (n : ℕ) {x : ℝ} (hx : x ∈ I) :
    ‖arch_piece k n x‖ ≤ 1/(n+1:ℝ)^2 := by
  have hpow : x^(k*(n+1)+1) ≤ 1 := pow_le_one₀ hx.1 hx.2
  rw [arch_piece, Real.norm_of_nonneg
    (div_nonneg (sub_nonneg.mpr hpow) (by positivity))]
  exact div_le_div₀ (by norm_num) (by cash [hx.1]) (by positivity) (by cash)

lemma arch_hasSum {k : ℕ} (hk : 0 < k) {x : ℝ} (hx : x ∈ I) :
    HasSum (fun n ↦ arch_piece k n x) (arch_series k x) :=
  (sqsum.of_norm_bounded (fun n ↦ arch_piece_bound hk n hx)).hasSum

private lemma series_moment (k n m : ℕ) (hk : 0 < k) (hs : n+2 = k*m) :
    Moment n (arch_series k) (H m) := by
  rw [← (diffs m).tsum_eq]
  refine (Moment.tsum_both (F := arch_piece k) (fun i ↦ ?_) sqsum ?_).1
  · refine (((unit n).sub (pow n _)).div _).reval ?_
    push_cast
    field_simp
    rw [show (n:ℝ) = k*m-2 by cash]
    cash
  · intro i x hx
    simp only [RCLike.ofReal_real_eq_id, id_eq, norm_mul, Real.norm_of_nonneg (pow_nonneg hx.1 _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hx.1 hx.2)).trans
      (arch_piece_bound hk i hx)

private lemma digamma_H (m : ℕ) :
    Complex.digamma (m+1) + (eulerMascheroniConstant : ℂ) = H m := by
  induction m with
  | zero => simp [H, Complex.digamma_one]
  | succ m ih =>
    have hn (l : ℕ) : (m+1 : ℂ) ≠ -l := by
      intro e; apply_fun Complex.re at e; simp at e; cash
    rw [H_succ]
    push_cast
    rw [Complex.digamma_apply_add_one _ hn, ← ih]; ring

lemma arch_moment (k n m : ℕ) (hk : 0 < k) (hs : n+2 = k*m) :
    Moment n (fun x ↦ (arch k x : ℂ))
      (-(Complex.digamma ((n+2)/(k:ℂ)) + (eulerMascheroniConstant : ℂ))) := by
  cases m with
  | zero => cash
  | succ m =>
    have hm : Moment n (arch k) (-H m) := by
      refine ((((line n).add (entropy n)).smul (k:ℝ)).sub (series_moment k n _ hk hs)).reval ?_
      rw [H_succ]
      field_simp
      cash
    refine hm.cast.reval ?_
    rw [Complex.ofReal_neg, ← digamma_H]
    have he : (n+2 : ℂ) = k*((m:ℂ)+1) := by exact_mod_cast hs
    rw [he, mul_div_cancel_left₀ _ (by exact_mod_cast hk.ne')]

lemma arch_one {x : ℝ} (hx : x ∈ Set.Ico 0 1) :
    arch 1 x = x*log x + (1-x)*log (1-x) := by
  let f (n : ℕ) := (1-x^(n+1))/(n+1 : ℝ)
  have ht : Tendsto f atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat ?_ ?_
    · exact Eventually.of_forall fun n ↦ div_nonneg
        (sub_nonneg.mpr (pow_le_one₀ hx.1 hx.2.le)) (by positivity)
    · exact Eventually.of_forall fun n ↦ div_le_div_of_nonneg_right
        (sub_le_self _ (pow_nonneg hx.1 _)) (by positivity)
  have hx' : |x| < 1 := by cash [hx.1, hx.2]
  have h : HasSum (fun n ↦ f n - f (n+1))
      (arch_series 1 x - (1-x)*(-log (1-x))) := by
    refine ((arch_hasSum (by norm_num) ⟨hx.1,hx.2.le⟩).sub
      ((Real.hasSum_pow_div_log_of_abs_lt_one hx').mul_left (1-x))).congr_fun fun n ↦ ?_
    simp [f,arch_piece]
    field_simp
    cash
  have h' := h.tendsto_sum_nat
  simp_rw [Finset.sum_range_sub'] at h'
  have he := tendsto_nhds_unique h' (ht.const_sub (f 0))
  rw [show f 0 = 1-x by simp [f]] at he
  cash unfold [arch]

lemma arch_small {k : ℕ} (hk : 0 < k) :
    ∃ A : ℝ, 0 < A ∧ ∀ x ∈ I,
      |arch k x - arch k 0| ≤ A*x*(1+|log x|) := by
  let B := ∑' n : ℕ, 1/(n+1:ℝ)^2
  have hB : 0 ≤ B := tsum_nonneg (fun _ ↦ by positivity)
  refine ⟨k+B, by positivity, ?_⟩
  rintro x ⟨h0,h1⟩
  have hd := (arch_hasSum hk (by simp [I] : (0:ℝ) ∈ I)).sub (arch_hasSum hk ⟨h0,h1⟩)
  have hp (n : ℕ) : arch_piece k n 0 - arch_piece k n x =
      x^(k*(n+1)+1)/((n+1)*(k*(n+1)+1 : ℝ)) := by
    rw [arch_piece, arch_piece, ← sub_div]
    simp
  simp_rw [hp] at hd
  have hl : 0 ≤ arch_series k 0 - arch_series k x :=
    hasSum_le (fun n ↦ by positivity) hasSum_zero hd
  have hu : arch_series k 0 - arch_series k x ≤ x*B := by
    refine hasSum_le (fun n ↦ ?_) hd (sqsum.hasSum.mul_left x)
    rw [← mul_div_assoc, mul_one, pow_succ]
    exact div_le_div₀ h0 (mul_le_of_le_one_left h0 (pow_le_one₀ h0 h1)) (by positivity)
      (by cash)
  cash unfold [arch]

end OAI.NumberTheory.RankCircuits.Zeta
