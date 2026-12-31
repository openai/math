module

public import OAI.NumberTheory.Langlands.EulerData.LFuncEuler
public import OAI.NumberTheory.Langlands.PNT.EulerEst.HatPrimes
public import OAI.NumberTheory.Langlands.WeightMonodromy.Frequency.FinishLaw
import OAI.Analysis.Langlands.LaplaceVerticalStrips
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Analytic continuation from a prime law

Partial summation for the logarithmic derivative, then integration
on the half-plane.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Frequency

open Analysis.Langlands

open PNT MeasureTheory Set Filter
open scoped Topology

private def H (a : ℝ) : Set ℂ := {z | a < z.re}

private lemma open_H (a : ℝ) : IsOpen (H a) := isOpen_lt continuous_const Complex.continuous_re

private lemma in_ball (a : ℝ) (z : ℂ) (h : z ∈ H a) :
    ∀ᶠ r : ℝ in atTop, z ∈ Metric.ball (r : ℂ) (r - a) := by
  have : 0 < z.re - a := sub_pos.mpr h
  filter_upwards [eventually_gt_atTop ((z.re^2 + z.im^2)/(z.re-a)), eventually_gt_atTop a]
    with r hr ha
  rw [div_lt_iff₀ this] at hr
  rw [Metric.mem_ball, dist_eq_norm]
  apply lt_of_pow_lt_pow_left₀ 2 (by linarith)
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp
  linarith [sq_nonneg z.re, sq_nonneg z.im, sq_nonneg a]

private lemma constant {s : Set ℂ} (hs : IsOpen s) (hc : Convex ℝ s)
    {g : ℂ → ℂ} (hg : ∀ z ∈ s, HasDerivAt g 0 z)
    {x y} (hx : x ∈ s) (hy : y ∈ s) : g x = g y :=
  hs.is_const_of_deriv_eq_zero hc.isPreconnected
    (fun z hz => (hg z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hg z hz).deriv) hx hy

private lemma primitive (a : ℝ) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (H a)) :
    Complex.IsExactOn f (H a) := by
  let B (r : ℝ) := Metric.ball (r : ℂ) (r-a)
  have sub (r) : B r ⊆ H a := by
    intro z hz
    rw [show z ∈ B r ↔ _ from Metric.mem_ball, dist_comm, dist_eq_norm] at hz
    have h := (Complex.re_le_norm _).trans_lt hz
    simp at h
    exact h
  let c : ℂ := a + 1
  have hc : c ∈ H a := by simp [c,H]
  choose G hc₀ hder using fun r =>
    ((hf.mono (sub r)).isExactOn_ball).with_val_at c 0
  let q z := Classical.epsilon fun r => z ∈ B r ∧ c ∈ B r
  refine ⟨fun z => G (q z) z, fun z hz => ?_⟩
  obtain ⟨r,hz,hcr⟩ := ((in_ball a z hz).and (in_ball a c hc)).exists
  refine (hder r z hz).congr_of_eventuallyEq ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
  have hq : w ∈ B (q w) ∧ c ∈ B (q w) := by
    exact Classical.epsilon_spec (p := fun r => w ∈ B r ∧ c ∈ B r) ⟨r,hw,hcr⟩
  apply sub_eq_zero.mp
  have hder' x (hx : x ∈ B r ∩ B (q w)) : HasDerivAt (fun y => G (q w) y - G r y) 0 x := by
    simpa using! (hder (q w) x hx.2).sub (hder r x hx.1)
  simpa [hc₀] using
    constant (Metric.isOpen_ball.inter Metric.isOpen_ball)
      ((convex_ball _ _).inter (convex_ball _ _)) hder' ⟨hw,hq.1⟩ ⟨hcr,hq.2⟩

open EulerEst

variable {K : Type} [Field K] [NumberField K] (D : EulerData K)

private lemma stair (x : ℝ) :
    psi D 0 x = ∑' p, (Ici (primeTimeK p)).indicator (fun _ => term D 0 p) x := by
  rw [tsum_eq_sum (s := (powers K).through (Real.exp x))]
  · exact Finset.sum_congr rfl fun p hp => by
      rw [Size.mem_through_exp, L_pow] at hp
      rw [indicator_of_mem (mem_Ici.mpr hp)]
  intro p hp
  rw [Size.mem_through_exp, L_pow] at hp
  exact indicator_of_notMem hp _

private lemma psi_meas : Measurable (psi D 0) := by
  rw [show psi D 0 = _ from funext (stair D)]
  exact Measurable.tsum fun _ => measurable_const.indicator measurableSet_Ici

variable {D} {z : ℂ}

private lemma staircase (h : D.HasGrowth 0) (hz : 1 < z.re) :
    laplace (psi D 0) (-z) = (∑' p, D.vonMangoldtTerm z p) / z := by
  have hz' : (-z).re < 0 := by rw [Complex.neg_re]; linarith
  let F p := (Ici (primeTimeK p)).indicator
    (fun x => Complex.exp (-z*x) * term D 0 p)
  have eq (x : ℝ) : Complex.exp (-z*x) • psi D 0 x = ∑' p, F p x := by
    rw [stair, smul_eq_mul, ← tsum_mul_left]
    exact tsum_congr fun p => (indicator_mul_right _ (fun x : ℝ => Complex.exp (-z*x)) _).symm
  simp_rw [laplace, eq]
  rw [← integral_tsum_of_summable_integral_norm, ← tsum_div_const]
  · apply tsum_congr
    intro p
    rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
      integral_mul_const, integral_exp_mul_complex_Ioi hz']
    simp [term, EulerData.vonMangoldtTerm]
    ring
  · intro p
    apply (integrable_indicator_iff measurableSet_Ici).mpr
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact (integrableOn_exp_mul_complex_Ioi hz' _).mul_const _
  · apply ((h.summable_vonMangoldtTerm (s := z) (by simpa)).norm.div_const z.re).congr
    intro p
    simp only [F, norm_indicator_eq_indicator_norm, norm_mul]
    rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi, integral_mul_const]
    simp only [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    rw [integral_exp_mul_Ioi hz']
    simp [term, EulerData.vonMangoldtTerm, Complex.norm_exp]
    ring

private def bulk (m : ℕ) : ℝ → ℂ :=
  (Ici 0).indicator fun x => Complex.exp x * m

private lemma bulk_transform (m : ℕ) (hz : 1 < z.re) :
    LaplaceIntegrable (bulk m) (-z) ∧ laplace (bulk m) (-z) = m / (z-1) := by
  have h : (1-z).re < 0 := by simpa
  have eq :
      (fun x : ℝ => Complex.exp (-z*x) • bulk m x) =
      (Ici 0).indicator fun x : ℝ => Complex.exp ((1-z)*x) * m := by
    ext1 x
    by_cases hx : x ∈ Ici (0:ℝ)
    · rw [bulk, indicator_of_mem hx, indicator_of_mem hx, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
      ring_nf
    simp [bulk, hx]
  unfold LaplaceIntegrable laplace
  rw [eq, integrable_indicator_iff measurableSet_Ici, integral_indicator measurableSet_Ici,
    integrableOn_Ici_iff_integrableOn_Ioi, integral_Ici_eq_integral_Ioi, integral_mul_const,
    integral_exp_mul_complex_Ioi h]
  refine ⟨(integrableOn_exp_mul_complex_Ioi h _).mul_const _, ?_⟩
  rw [show 1-z = -(z-1) by ring, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    neg_div_neg_eq]
  ring

open Real

private lemma absorb (n : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ A : ℝ, ∀ x : ℝ, 0 ≤ x → (1+x)^n ≤ A * exp (ε*x) := by
  refine ⟨(ε^n)⁻¹ * n.factorial * exp ε, fun x hx => ?_⟩
  have h := Real.pow_div_factorial_le_exp (ε * (1+x)) (by positivity) n
  rw [mul_pow, div_le_iff₀ (by positivity), mul_add, mul_one, exp_add] at h
  rw [mul_assoc, mul_assoc, le_inv_mul_iff₀ (by positivity)]
  exact h.trans (le_of_eq (by ring))

variable {m : ℕ}

private lemma psi_bound (h : D.Tempered) (hl : Law (ideals K) (primeCoeff D) m)
    {ε : ℝ} (he : 0 < ε) :
    ∃ A : ℝ, ∀ x : ℝ, 0 ≤ x →
      ‖psi D 0 x - bulk m x‖ ≤ A * exp ((1/2 + ε)*x) := by
  obtain ⟨R,hR⟩ := h.growth.card_bdd
  obtain ⟨C,n,hc,h₁⟩ := hl
  obtain ⟨B,hB⟩ := absorb n he
  let g := 1 + Real.log 2
  have hg : 0 ≤ g := by unfold g; positivity
  refine ⟨16 * Module.finrank ℚ K * R + C * B * g, fun x hx => ?_⟩
  rw [add_mul]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (theta D 0 x) _).trans
  apply add_le_add
  · apply (diff_le h hR 0 hx).trans
    gcongr
    nlinarith
  have ht : ‖theta D 0 x - bulk m x‖ ≤ C * (exp (x/2) * (1+x)^n * g) := by
    have eq : bulk m x = m * twistedMain 0 (exp x) := by simp [bulk, twistedMain, hx, mul_comm]
    have et : twist (ideals K) (primeCoeff D) 0 = weight D 0 := rfl
    rw [eq, theta, ← et]
    simpa [envelope,g, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (exp_pos x), div_eq_mul_inv]
      using h₁ 0 _ (one_le_exp hx)
  rw [show (1/2 + ε) * x = x/2 + ε*x by ring, exp_add]
  calc
    _ ≤ _ := ht
    _ ≤ C * (exp (x/2) * (B * exp (ε*x)) * g) := by gcongr; exact hB x hx
    _ = _ := by ring

private lemma lap_int (h : D.Tempered) (hl : Law (ideals K) (primeCoeff D) m)
    (hz : z.re < -(1/2)) :
    LaplaceIntegrable (psi D 0 - bulk m) z := by
  obtain ⟨ε,he,hε⟩ := exists_between (show 0 < -z.re-1/2 by linarith)
  obtain ⟨A,hA⟩ := psi_bound h hl he
  let b := z.re + (1/2 + ε)
  have hb : b < 0 := by unfold b; linarith
  have i : Integrable ((Ici 0).indicator fun x => A * exp (b*x)) := by
    rw [integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
    exact (integrableOn_exp_mul_Ioi hb 0).const_mul _
  refine i.mono' (Measurable.aestronglyMeasurable ?_) (ae_of_all _ fun x => ?_)
  · refine Measurable.smul
      (by fun_prop : Measurable (fun x : ℝ => Complex.exp (z*x))) ((psi_meas D).sub ?_)
    unfold bulk; apply Measurable.indicator _ measurableSet_Ici; fun_prop
  rw [Pi.sub_apply]
  by_cases hx : 0 ≤ x
  · rw [indicator_of_mem (mem_Ici.mpr hx), norm_smul, Complex.norm_exp, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    apply (mul_le_mul_of_nonneg_left (hA x hx) (exp_pos _).le).trans
    rw [show b*x = _ from add_mul z.re (1/2+ε) x, exp_add]
    exact le_of_eq (by ring)
  have he : psi D 0 x = 0 := by
    rw [stair]
    refine Eq.trans ?_ (tsum_zero (β := FinPlace K × ℕ+) (L := .unconditional _))
    exact tsum_congr fun p => indicator_of_notMem (fun h => hx ((primeTimeK_pos p).le.trans h)) _
  simp [he, bulk, hx]

private def derivErr (D : EulerData K) (m : ℕ) (z : ℂ) :=
  -(z * laplace (psi D 0 - bulk m) (-z)) - m

private lemma holo (h : D.Tempered) (hl : Law (ideals K) (primeCoeff D) m) :
    DifferentiableOn ℂ (derivErr D m) (H (1/2)) := by
  intro z hz
  have hn : (-z).re < -(1/2) := by simpa [H] using hz
  have hv := (Complex.continuous_re.continuousAt.eventually (gt_mem_nhds hn)).mono
    (fun x hx => lap_int h hl hx)
  exact ((differentiableAt_id.mul
    ((hasDerivAt_laplace hv).differentiableAt.comp z differentiableAt_id.neg)).neg.sub_const _
  ).differentiableWithinAt

private def rzlog (D : EulerData K) (m : ℕ) (z : ℂ) :=
  D.logEuler z + m * Complex.log (z-1)

private lemma rzlog_deriv (h : D.Tempered) (hl : Law (ideals K) (primeCoeff D) m)
    (hz : 1 < z.re) :
    HasDerivAt (rzlog D m) (derivErr D m z) z := by
  have hsl : z-1 ∈ Complex.slitPlane := Or.inl (by simpa)
  have hd := (h.growth.hasDerivAt_logEuler (s := z) (by simpa)).add
    ((((hasDerivAt_id' z).sub_const (1 : ℂ)).clog hsl).const_mul (m : ℂ))
  obtain ⟨hb,he⟩ := bulk_transform m hz
  have eq := laplace_add (lap_int h hl (z := -z) (by rw [Complex.neg_re]; linarith)) hb
  simp only [Pi.sub_apply, sub_add_cancel, staircase h.growth hz, he] at eq
  have hz₀ : z ≠ 0 := by rintro rfl; norm_num at hz
  have hz₁ : z-1 ≠ 0 := sub_ne_zero.mpr (by rintro rfl; simp at hz)
  rw [div_eq_iff hz₀] at eq
  rw [eq] at hd
  convert! hd using 1
  unfold derivErr
  field_simp
  ring

private lemma summable_factor (h : D.Tempered) (hz : 1 < z.re) :
    Summable (fun v => ‖D.localFinite v z - 1‖) := by
  have hs := (h.growth.summable_logTerm (s := z) (by simpa)).prod.norm
  apply Summable.norm
  refine (hs.mul_left 2).of_norm_bounded_eventually ?_
  filter_upwards [hs.tendsto_cofinite_zero.eventually (ge_mem_nhds zero_lt_one)] with v hv
  obtain ⟨L,hL,he⟩ := h.growth.localFinite_hasSum_logTerm (s := z) (by linarith) v
  rw [← he, ← hL.tsum_eq]
  exact Complex.norm_exp_sub_one_le hv

/-- Meromorphic continuation beyond the half line (return a holomorphic,
nowhere vanishing numerator). -/
public theorem continuation (h : D.Tempered) (hl : Law (ideals K) (primeCoeff D) m) :
    ∃ F : ℂ → ℂ,
      (∀ z, 1/2 < z.re → AnalyticAt ℂ F z ∧ F z ≠ 0) ∧
      ∀ z, 1 < z.re →
        Summable (fun v => ‖D.localFinite v z - 1‖) ∧
        HasProd (fun v => D.localFinite v z) (F z / (z-1)^m) := by
  obtain ⟨g,e,hg⟩ := (primitive _ (holo h hl)).with_val_at 2 (rzlog D m 2)
  refine ⟨fun z => Complex.exp (g z), fun z hz => ⟨?_, Complex.exp_ne_zero _⟩, fun z hz => ?_⟩
  · have dg : DifferentiableOn ℂ g (H (1/2)) :=
      fun s hs => (hg s hs).differentiableAt.differentiableWithinAt
    exact (dg.analyticAt ((open_H _).mem_nhds hz)).cexp
  refine ⟨summable_factor h hz, ?_⟩
  have eq : g z = rzlog D m z := by
    have dc (s : ℂ) (hs : 1 < s.re) : HasDerivAt (g - rzlog D m) 0 s := by
      simpa using! (hg s (show 1/2 < s.re by linarith)).sub (rzlog_deriv h hl hs)
    simpa [e, sub_eq_zero] using constant (open_H 1)
      (convex_halfSpace_gt Complex.reLm.isLinear _) dc hz
      (show (2 : ℂ) ∈ H 1 by norm_num [H])
  have hne : z - 1 ≠ 0 := sub_ne_zero.mpr (by rintro rfl; simp at hz)
  change HasProd _ (Complex.exp (g z) / (z-1)^m)
  rw [eq, rzlog, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_log hne,
    mul_div_cancel_right₀ _ (pow_ne_zero _ hne)]
  exact h.growth.hasProd_exp_logEuler (by simpa)

end OAI.NumberTheory.Langlands.WeightMonodromy.Frequency
