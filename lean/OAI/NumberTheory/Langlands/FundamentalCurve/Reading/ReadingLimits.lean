module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Reading.ReadingDecode
public import OAI.NumberTheory.Langlands.EulerData.Trace
import OAI.NumberTheory.Langlands.LFuncPrimes
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Pulse limits in the explicit formula
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reading

open Analysis.Langlands

open Complex Filter Topology MeasureTheory Set
open scoped ContDiff ComplexConjugate

variable {r : ℝ} (a : ℝ) (hr : 0 < r)

include hr

lemma smooth : ContDiff ℝ ∞ (pulse a r) := by
  unfold pulse
  simp only [dite_eq_left hr]
  exact ofRealCLM.contDiff.comp (ContDiffBump.contDiff _)

lemma compact : HasCompactSupport (pulse a r) := by
  unfold pulse
  simp only [dite_eq_left hr]
  exact (ContDiffBump.hasCompactSupport _).comp_left ofReal_zero

private lemma center : pulse a r a = 1 := by
  rw [pulse, dite_eq_left hr, ofReal_eq_one]
  exact ContDiffBump.one_of_mem_closedBall _ (Metric.mem_closedBall_self (half_pos hr).le)

private lemma bound (x) : ‖pulse a r x‖ ≤ 1 := by
  rw [pulse, dite_eq_left hr, norm_real, Real.norm_of_nonneg (ContDiffBump.nonneg _)]
  exact ContDiffBump.le_one _

private lemma vanishes {x} (h : r ≤ dist x a) : pulse a r x = 0 := by
  rw [pulse, dite_eq_left hr, ofReal_eq_zero, ← Function.notMem_support,
      ContDiffBump.support_eq, Metric.mem_ball, not_lt]
  exact h

private lemma nonpos (h : r ≤ a) {x} (hx : x ≤ 0) : pulse a r x = 0 :=
  vanishes a hr (by rw [dist_comm, Real.dist_eq]; exact le_abs.mpr (Or.inl (by linarith)))

omit hr

variable {a}

private lemma tendsto_integral {f : ℝ → ℂ} (hf : ContinuousAt f a) :
    Tendsto (fun r => ∫ x, f x * pulse a r x) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨d, hd, he⟩ := Metric.eventually_nhds_iff.mp
    (hf.norm.eventually (eventually_lt_nhds (lt_add_one _)))
  have ht : Tendsto (fun r => (‖f a‖+1) * (2*r)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).const_mul 2).const_mul (‖f a‖+1)
  apply squeeze_zero_norm' _ ht
  filter_upwards [Ioo_mem_nhdsGT hd] with r hr
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.ball a r),
    ← Real.volume_real_ball (a := a) hr.1.le]
  · apply norm_setIntegral_le_of_norm_le_const (by rw [Real.volume_ball]; exact ENNReal.ofReal_lt_top)
    intro x hx
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (bound a hr.1 x)).trans
      (he ((Metric.mem_ball.mp hx).trans hr.2)).le
  · intro x hx
    rw [vanishes a hr.1 (not_lt.mp hx), mul_zero]

lemma tendsto_laplace (s : ℂ) :
    Tendsto (fun r => laplace (pulse a r) s) (𝓝[>] 0) (𝓝 0) :=
  tendsto_integral (f := fun x => exp (s * x)) (by fun_prop)

private lemma tendsto_archDist (ha : 0 < a) (μ : ℂ) :
    Tendsto (fun r => archDist μ (pulse a r)) (𝓝[>] 0) (𝓝 0) := by
  let f (x : ℝ) := exp (-(1/2 + μ)*x) / (1 - exp (-2*x))
  have hf : ContinuousAt f a := by
    apply ContinuousAt.div (by fun_prop) (by fun_prop)
    have h : 1 - Real.exp (-2*a) ≠ 0 :=
      sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (by linarith)).ne'
    simpa [ofReal_exp] using ofReal_ne_zero.mpr h
  apply (tendsto_integral hf).congr'
  filter_upwards [Ioo_mem_nhdsGT ha] with r hr
  have h0 := nonpos a hr.1 hr.2.le le_rfl
  rw [archDist, h0, mul_zero, zero_add, setIntegral_eq_integral_of_forall_compl_eq_zero]
  · apply integral_congr_ae
    filter_upwards with x
    simp [archIntegrand, f, h0, div_mul_eq_mul_div]
  · intro x hx
    simp [archIntegrand, h0, nonpos a hr.1 hr.2.le (not_lt.mp hx)]

variable {F : Type} [Field F] [NumberField F] (D : EulerData F)

private lemma half_zero (h : ℝ → ℂ) (he : ∀ x, 0 ≤ x → h x = 0) :
    D.half h = 0 := by
  have hp : D.primeTerm h = fun _ => 0 := funext fun p => by
    rw [EulerData.primeTerm, he _ (primeTimeK_pos p).le, mul_zero]
  have ha (μ : ℂ) : archDist μ h = 0 := by
    rw [archDist, he _ le_rfl, mul_zero, zero_add]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    simp [archIntegrand, he _ le_rfl, he _ (mem_Ioi.mp hx).le]
  simp [EulerData.half, hp, he _ le_rfl, ha]

private def term (a : ℝ) (p : FinPlace F × ℕ+) : ℂ :=
  if primeTimeK p = a then primeWeightK p * D.coeff p else 0

private lemma tendsto_trace (ha : 0 < a) (S : Finset (FinPlace F × ℕ+))
    (hS : ∀ p, primeTimeK p ≤ a+1 → p ∈ S) :
    Tendsto (fun r => D.trace (pulse a r)) (𝓝[>] 0) (𝓝 (∑ p ∈ S, term D a p)) := by
  have harch (s : Multiset ℂ) : Tendsto
      (fun r => (s.map (fun μ => archDist μ (pulse a r))).sum)
      (𝓝[>] 0) (𝓝 0) := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons x s ih => simpa using (tendsto_archDist ha x).add ih
  have hprime (p) : Tendsto (fun r => D.primeTerm (pulse a r) p)
      (𝓝[>] 0) (𝓝 (term D a p)) := by
    apply tendsto_const_nhds.congr'
    unfold term EulerData.primeTerm
    by_cases e : primeTimeK p = a
    · filter_upwards [self_mem_nhdsWithin] with r hr
      rw [ite_eq_left e, e, center a hr, mul_one]
    · filter_upwards [Ioo_mem_nhdsGT (dist_pos.mpr e)] with r hr
      rw [ite_eq_right e, vanishes a hr.1 hr.2.le, mul_zero]
  have h := (tendsto_finsetSum S (fun p _ => hprime p)).add (harch D.shifts)
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [Ioo_mem_nhdsGT ha, Ioo_mem_nhdsGT zero_lt_one] with r hr h1
  rw [EulerData.trace, half_zero D (fun x => conj (pulse a r (-x))), map_zero, add_zero,
    EulerData.half, nonpos a hr.1 hr.2.le le_rfl, mul_zero, sub_zero,
    tsum_eq_sum (s := S)]
  · intro p hp
    rw [EulerData.primeTerm, vanishes a hr.1, mul_zero]
    rw [Real.dist_eq]
    exact (by linarith [lt_of_not_ge (mt (hS p) hp), h1.2] : r ≤ primeTimeK p - a).trans
      (le_abs_self _)
  · intro x hx
    rw [nonpos a hr.1 hr.2.le (neg_nonpos.mpr hx), map_zero]

/-- Difference of trace distributions at a positive time isolates the atom where
otherwise-matching local root lists differ. -/
lemma tendsto_trace_sub (E : EulerData F) (v : FinPlace F) (k : ℕ+)
    (hv : E.roots v = 0)
    (hw : ∀ w : FinPlace F, w.p = v.p → w ≠ v → E.roots w = D.roots w) :
    Tendsto (fun r => D.trace (pulse (primeTimeK (v,k)) r) -
        E.trace (pulse (primeTimeK (v,k)) r))
      (𝓝[>] 0) (𝓝 (primeWeightK (v,k) * D.coeff (v,k))) := by
  let a := primeTimeK (v,k)
  have ha : 0 < a := primeTimeK_pos _
  have hfin : {p : FinPlace F × ℕ+ | ¬ a+1 < primeTimeK p}.Finite :=
    (tendsto_primeTimeK F).eventually (eventually_gt_atTop _)
  let S := hfin.toFinset
  have hS : ∀ p, primeTimeK p ≤ a+1 → p ∈ S := by simp [S]
  have h := (tendsto_trace D ha S hS).sub (tendsto_trace E ha S hS)
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem (v,k)
    (hS (v,k) (by simp [a]))] at h
  · simpa [term, a, EulerData.coeff, hv] using h
  rintro ⟨w,n⟩ - hn
  unfold term
  by_cases e : primeTimeK (w,n) = a
  · have ep : w.p = v.p := by
      have he := congrArg Real.exp e
      rw [exp_primeTimeK, exp_primeTimeK] at he
      exact prime_eq_of_primeNormK_eq (p := (w,n)) (r := (v,k)) (Nat.cast_injective he)
    have ne : w ≠ v := by
      rintro rfl
      have hk : n = k :=
        Subtype.ext (Nat.cast_injective (mul_right_cancel₀ w.logNorm_pos.ne' e))
      subst n
      exact hn rfl
    simp [e, EulerData.coeff, hw w ep ne]
  · simp [e]

end OAI.NumberTheory.Langlands.FundamentalCurve.Reading
