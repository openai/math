module

public import OAI.NumberTheory.Langlands.PNT.OscPNT.Osc
import OAI.NumberTheory.Langlands.PNT.EulerEst.Certificate.CertRates
public import OAI.NumberTheory.Langlands.PNT.EulerEst.Certificate
public import OAI.NumberTheory.Langlands.HadamardAPI
public import OAI.NumberTheory.Langlands.WeilFormula.WeilAPI
import OAI.NumberTheory.Langlands.PNT.Poisson
import OAI.NumberTheory.Langlands.LFunctionContinuation
import OAI.NumberTheory.Langlands.LFuncPrimes
import Mathlib.Analysis.PSeries

/-!
Certification from Weil's formula and Hadamard theory.
-/

public section

namespace OAI.NumberTheory.Langlands.PNT.EulerEst
open Real
open Complex (I)

private noncomputable def series : ℝ := ∑' n : ℕ, 1 / (n : ℝ)^2

private lemma series_nn : 0 ≤ series := tsum_nonneg fun _ => by positivity

private noncomputable def constant : ℝ := 10 * (series + 2 * (dg+1) + 2)

private lemma constant_bound : 1 ≤ constant := by
  unfold constant; linarith [series_nn, dg_pos]

variable {K : Type} [Field K] [NumberField K]
  {D : EulerData K} {b R : ℕ} (h : Admissible D b)
  (hr : ∀ v, (D.roots v).card ≤ R)
  {s : ℂ}

include h hr in
private lemma decay (hs : 3 ≤ s.re) (p : FinPlace K × ℕ+) :
    ‖D.vonMangoldtTerm s p‖ ≤ R * (1 / (primeNormK p : ℝ)^2) := by
  have hl : p.1.logNorm ≤ primeTimeK p :=
    le_mul_of_one_le_left p.1.logNorm_pos.le (by exact_mod_cast p.2.2)
  rw [EulerData.vonMangoldtTerm, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg p.1.logNorm_pos.le, Complex.norm_exp]
  simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero]
  calc
    _ ≤ exp (primeTimeK p) * R * exp (-3 * primeTimeK p) := by
      have := primeTimeK_pos p
      gcongr
      · linarith [add_one_le_exp (primeTimeK p)]
      · exact coeff_le h.tempered hr p
    _ = _ := by
      rw [mul_comm _ (R : ℝ), mul_assoc, ← exp_add, ← exp_primeTimeK, sq,
        ← exp_add, one_div, ← exp_neg]
      ring_nf

include h hr in
private lemma logd_decay (hs : 3 ≤ s.re) :
    (logDeriv D.L s).re ≤ series * (Module.finrank ℚ K * (R : ℝ)) := by
  refine (Complex.re_le_norm _).trans ?_
  rw [← norm_neg]
  apply le_of_tendsto (h.continuation.hasSum_neg_logDeriv_L h.tempered.growth
    (by linarith : 0+1 < s.re)).norm
  filter_upwards with f
  refine (norm_sum_le_of_le _ (fun p _ => decay h hr hs p)).trans ?_
  rw [← Finset.mul_sum, mul_comm _ (R : ℝ), mul_left_comm series, mul_comm series]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (sum_comp_primeNormK_le K (f := fun n => 1 / (n : ℝ)^2)
    (fun _ => by positivity) f).trans ?_
  exact mul_le_mul_of_nonneg_left
    ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).sum_le_tsum _ (by
      intros; positivity)) (by positivity)

variable {r τ : ℝ}

private lemma kernel_le (hr : 1 ≤ r) (hx : s.re = 2+r) (hy : s.im = -τ)
    {z : ℂ} (hz : z.re ∈ Set.Icc (0:ℝ) 1) :
    Hat.kernel r (z + I*τ) ≤ 10 * poisson s z := by
  rw [Hat.kernel, poisson_eq, hx, hy, show (z + I*τ).im = z.im+τ by simp,
    show -τ-z.im = -(z.im+τ) by ring, neg_sq, ← mul_div_assoc]
  have rx : r ≤ 2+r-z.re := by linarith [hz.2]
  have xr : 2+r-z.re ≤ 3*r := by linarith [hz.1]
  set m := max r |z.im+τ|
  have rm : r ≤ m := le_max_left ..
  have ym : |z.im+τ| ≤ m := le_max_right ..
  have rp : 0 < r := by linarith
  have xp := rp.trans_le rx
  have mp := rp.trans_le rm
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ (2+r-z.re) * ((3*m)^2 + m^2) := by
      gcongr 1
      exact add_le_add (pow_le_pow_left₀ xp.le (by linarith) _)
        (sq_le_sq.mpr (ym.trans (le_abs_self _)))
    _ = _ := by ring

private lemma log_le (hr : 1 ≤ r) (hx : s.re = 2+r) (hy : s.im = -τ) :
    log (2 + ‖s‖) ≤ 2 * (1 + log r + log (2 + |τ|)) := by
  have rp : 0 < r := by linarith
  have norm : ‖s‖ ≤ 2+r+|τ| := by
    simpa [hx, hy, abs_of_pos (by linarith : 0 < 2+r)] using Complex.norm_le_abs_re_add_abs_im s
  calc
    _ ≤ log (3*r*(2+|τ|)) := log_le_log (by positivity) (by nlinarith [abs_nonneg τ])
    _ ≤ _ := by
      rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)]
      linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3), log_nonneg hr,
        log_nonneg (show 1 ≤ 2+|τ| by linarith [abs_nonneg τ])]

include h hr in
private lemma count [Hadamard] (τ : ℝ) (hr' : 1 ≤ r) (f : Finset ℂ) :
    ∑ z ∈ f, mult D z * Hat.kernel r (z + I*τ) ≤
      constant * cost D b R (1 + log r + log (2 + |τ|)) := by
  let s : ℂ := ⟨2+r,-τ⟩
  have hs : 3 ≤ s.re := by change 3 ≤ 2+r; linarith
  have h₀ : 1 < s.re := by linarith
  set x := 1 + log r + log (2 + |τ|)
  have hx : 1 ≤ x :=
    le_add_of_le_of_nonneg (le_add_of_nonneg_right (log_nonneg hr'))
      (log_nonneg (by linarith [abs_nonneg τ]))
  have hpow (z : ℂ) (hz : z.re ≤ 1) : b * poisson s z ≤ cost D b R x := by
    refine (mul_le_of_le_one_right (by positivity) ?_).trans
      ((pole_le_sizeCost ..).trans (cost_size D b R hx))
    rw [← inv_one]; exact poisson_le zero_lt_one
      (le_trans (by rw [Complex.sub_re]; linarith) (Complex.re_le_norm (s-z)))
  calc
    _ ≤ 10 * ∑ z ∈ f, mult D z * poisson s z := by
      rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro z _
      rcases (mult_nonneg D z).eq_or_lt with e|e
      · simp [← e]
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (kernel_le hr' rfl rfl
        (h.pair.support ((mult_pos D).mp e).ne')) e.le
    _ ≤ _ := by
      rw [constant, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine (h.pair.inequality h₀ R (2*x) (log_le hr' rfl rfl) f).trans ?_
      have hp := (logd_decay h hr hs).trans (mul_le_mul_of_nonneg_left
        ((degree_le_sizeCost ..).trans (cost_size D b R hx)) series_nn)
      have hc : cost D b R (2*x) ≤ 2*cost D b R x :=
        cost_le _ _ _ (by norm_num) le_rfl
      linarith only [hp, hpow 1 le_rfl, hpow 0 zero_le_one, mul_le_mul_of_nonneg_left hc
        (show 0 ≤ dg+1 by linarith [dg_pos])]

lemma certificates [Hadamard] [WeilFormula] :
    ∃ C : ℝ, 0 < C ∧
      ∀ {K : Type} [Field K] [NumberField K] {D : EulerData K} {b R : ℕ},
      Admissible D b → (∀ v, (D.roots v).card ≤ R) → Certificate D b R C := by
  refine ⟨constant, zero_lt_one.trans_le constant_bound, fun h hr =>
    ⟨h.tempered,hr,constant_bound, ?_, fun τ => count h hr τ⟩⟩
  intro H τ
  obtain ⟨_,he⟩ := h.fe
  have ht : IsWeilTest (test H τ) :=
    ⟨test_cont .., test_support .., test_lip .., test_decay _ _⟩
  have hf := WeilFormula.formula h.continuation he h.order ht
  simp_rw [test_transform] at hf
  simpa only [zero_add] using h.pair.hasSum (f := fun z => H.L (z + I*τ))
    (by simpa [Complex.real_smul] using hf)

variable [Hadamard] [WeilFormula]

include h in
lemma certify : ∃ (R : ℕ) (C : ℝ), Certificate D b R C := by
  obtain ⟨_,_,hc⟩ := certificates
  obtain ⟨_,hr⟩ := h.tempered.growth.card_bdd
  exact ⟨_,_,hc h hr⟩

lemma euler : EulerPNT where
  standard h hz := let ⟨_,_,hc⟩ := certify h; hc.standard hz
  sharp h hz := let ⟨_,_,hc⟩ := certify h; hc.sharp hz
  uniform := by
    obtain ⟨C,hC,hc⟩ := certificates
    exact ⟨720*C, by positivity, fun h hz hr => (hc h hr).uniform hz⟩

lemma osc : OscPNT where
  law h hz := let ⟨_,_,hc⟩ := certify h; hc.osc hz

end OAI.NumberTheory.Langlands.PNT.EulerEst
