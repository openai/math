module

public import OAI.NumberTheory.Langlands.PNT.Size.Endpoint
public import OAI.NumberTheory.Langlands.PNT.Rate
import OAI.NumberTheory.Langlands.PNT.Rate.Tail
import OAI.NumberTheory.Langlands.PNT.Size.Abel
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! From cumulative theta estimates to uniform Mertens estimates. -/

namespace OAI.NumberTheory.Langlands.PNT.Size
open Real Set MeasureTheory

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  (S : Size ι) (w : ι → E) {a b : ℝ} {J : Set ℝ}

private lemma mass_cut (hb : 0 ≤ b) (hJ : Cut b J) :
    S.mass w J = exp (-b) • S.total w J +
      ∫ t in 0..b, exp (-t) • S.total w (Iio t) := by
  have hd (x : ℝ) (_ : x ∈ Icc 0 b) :
      HasDerivAt (fun t => exp (-t)) (-exp (-x)) x := by
    simpa using (hasDerivAt_id' x).neg.exp
  have he := S.abel w hb (fun i => (S.L_pos i).le) hJ
    (g := fun t => -exp (-t)) (by fun_prop) _ hd
  simp only [neg_smul, intervalIntegral.integral_neg, sub_neg_eq_add] at he
  rw [← he]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [smul_smul, exp_neg, S.exp_L, div_eq_mul_inv, mul_comm]

private lemma mass_error (ha : 0 ≤ a) (hab : a ≤ b) {I : Set ℝ} (hI : Cut a I) (hJ : Cut b J)
    (hIJ : I ⊆ J) (d : E) :
    S.mass w (J \ I) - (b-a) • d =
      ((exp (-b) • S.total w J - d) - (exp (-a) • S.total w I - d)) +
      ∫ t in a..b, exp (-t) • S.total w (Iio t) - d := by
  have hi {u v : ℝ} (huv : u ≤ v) : IntervalIntegrable
      (fun t => exp (-t) • S.total w (Iio t)) volume u v :=
    S.intervalIntegrable_smul_total w huv (by fun_prop)
  rw [S.mass_sdiff w hIJ hJ.bddAbove, S.mass_cut w ha hI,
    S.mass_cut w (ha.trans hab) hJ, intervalIntegral.integral_sub (hi hab)
      intervalIntegrable_const, intervalIntegral.integral_const,
    ← intervalIntegral.integral_add_adjacent_intervals (hi ha) (hi hab)]
  abel

/-- Uniform estimate with constants depending only on the theta error. -/
public lemma norm_mass_window {d : E} {c C : ℝ} (r : Rate) (hc : 0 < c) (hC : 0 ≤ C)
    (h : ∀ t : ℝ, 0 ≤ t →
      ‖S.theta w (exp t) - exp t • d‖ ≤ C * exp t * r.decay c t)
    {s : Set ℝ} (hs : Window a b s) (ha : 0 ≤ a) :
    ‖S.mass w s - (b-a) • d‖ ≤ C * (154 + 4/c^2) * r.decay (c/2) a := by
  have he {t : ℝ} {K : Set ℝ} (ht : 0 ≤ t) (hK : Cut t K) :
      ‖exp (-t) • S.total w K - d‖ ≤ C * r.decay c t := by
    rw [show exp (-t) • S.total w K - d =
      exp (-t) • (S.total w K - exp t • d) by
        rw [smul_sub, smul_smul, ← exp_add, neg_add_cancel, exp_zero, one_smul]]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    have hcont : Continuous (fun t : ℝ => C * exp t * r.decay c t) :=
      (continuous_const.mul continuous_exp).mul (r.continuous c)
    refine (mul_le_mul_of_nonneg_left (S.norm_total_cut hcont h ht hK) (exp_pos _).le).trans ?_
    rw [mul_comm C, mul_assoc (exp t), ← mul_assoc, ← exp_add,
      neg_add_cancel, exp_zero, one_mul]
  have hi : ‖∫ t in a..b, exp (-t) • S.total w (Iio t) - d‖ ≤
      C * ((26 + 4/c^2) * r.decay (c/2) a) := by
    have hic : IntervalIntegrable (fun t => C * r.decay c t) volume a b :=
      (continuous_const.mul (r.continuous c)).intervalIntegrable _ _
    refine (intervalIntegral.norm_integral_le_of_norm_le hs.le
      (Filter.Eventually.of_forall ?_) hic).trans ?_
    · exact fun t ht => he (ha.trans ht.1.le) ⟨.rfl, Iio_subset_Iic_self⟩
    · rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (r.tail hs.le ha hc) hC
  have he' {t : ℝ} {K : Set ℝ} (ht : a ≤ t) (hK : Cut t K) :
      ‖exp (-t) • S.total w K - d‖ ≤ C * (64 * r.decay (c/2) a) :=
    (he (ha.trans ht) hK).trans
      (mul_le_mul_of_nonneg_left (r.decay_mono_bound ht ha hc) hC)
  obtain ⟨I, J, hI, hJ, hIJ, rfl⟩ := hs.exists_cuts
  rw [S.mass_error w ha hs.le hI hJ hIJ]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add ((norm_sub_le _ _).trans
    (add_le_add (he' hs.le hJ) (he' le_rfl hI))) hi).trans (le_of_eq ?_)
  ring

end OAI.NumberTheory.Langlands.PNT.Size
