module

public import OAI.NumberTheory.Langlands.GaussianBasic
import Mathlib.Analysis.Calculus.DSlope

/-!
# Dyadic CLT and Gaussianity criterion for square chains
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace OAI.NumberTheory.Langlands


variable {μ : Measure ℝ}

lemma excTail_nonneg (μ : Measure ℝ) (s : ℝ) : 0 ≤ excTail μ s := Real.sqrt_nonneg _

lemma excTail_sq (μ : Measure ℝ) (s : ℝ) :
    excTail μ s ^ 2 = ∫ x, (max (|x| - s) 0) ^ 2 ∂μ :=
  Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)

lemma excTail_zero (μ : Measure ℝ) : excTail μ 0 = √(∫ x, x ^ 2 ∂μ) := by
  simp [excTail, abs_nonneg]

lemma excTail_scale (μ : Measure ℝ) (a s : ℝ) :
    excTail (μ.map (a * ·)) (|a| * s) = |a| * excTail μ s := by
  rw [excTail, integral_map (by fun_prop) (by fun_prop)]
  have e (x : ℝ) : max (|a * x| - |a| * s) 0 = |a| * max (|x| - s) 0 := by
    rw [abs_mul, ← mul_sub, mul_max_of_nonneg _ _ (abs_nonneg a), mul_zero]
  simp_rw [e, mul_pow]
  rw [integral_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg _)]
  rfl

lemma integrable_excTail [IsFiniteMeasure μ] (h : MemLp id 2 μ) (s : ℝ) :
    Integrable (fun x ↦ (max (|x| - s) 0) ^ 2) μ :=
  ((h.abs.sub (memLp_const s)).sup (memLp_const (0 : ℝ))).integrable_sq

lemma antitone_excTail [IsFiniteMeasure μ] (h : MemLp id 2 μ) : Antitone (excTail μ) := by
  intro s t hst
  refine Real.sqrt_le_sqrt (integral_mono (integrable_excTail h _) (integrable_excTail h _)
    (fun x ↦ pow_le_pow_left₀ (le_max_right _ _) ?_ _))
  exact max_le_max (sub_le_sub_left hst _) le_rfl

lemma tendsto_excTail (h : MemLp id 2 μ) : Tendsto (excTail μ) atTop (𝓝 0) := by
  suffices ht : Tendsto (fun s : ℝ ↦ ∫ x, (max (|x| - s) 0) ^ 2 ∂μ) atTop (𝓝 (∫ _, 0 ∂μ)) by
    simpa only [integral_zero, Real.sqrt_zero] using! ht.sqrt
  refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ x ^ 2)
    (.of_forall fun _ ↦ by fun_prop) ?_ h.integrable_sq ?_
  · filter_upwards [eventually_ge_atTop 0] with s hs
    refine ae_of_all _ fun x ↦ ?_
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs x]
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le (sub_le_self _ hs) (abs_nonneg _)) _
  · refine ae_of_all _ fun x ↦ tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop |x|] with s hs
    rw [max_eq_right (sub_nonpos.mpr hs)]
    norm_num

namespace DyadicTail

variable {μ ν : ℕ → Measure ℝ}

lemma iff_sq : DyadicTail μ ↔
    ∀ s > 0, Tendsto (fun n ↦ 2 ^ n * excTail (μ n) s ^ 2) atTop (𝓝 0) := by
  constructor
  · intro h s hs
    simpa [mul_pow, Real.sq_sqrt (pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) _)]
      using (h s hs).pow 2
  · intro h s hs
    simpa [Real.sqrt_mul (pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) _),
      Real.sqrt_sq (excTail_nonneg _ _)] using (h s hs).sqrt

/-- Transfer dyadic tails by a pointwise estimate at fixed thresholds, allowing a
constant factor and threshold change. -/
lemma of_le (h : DyadicTail ν)
    (hle : ∀ s > 0, ∃ t > 0, ∃ C : ℝ, ∀ n, excTail (μ n) s ≤ C * excTail (ν n) t) :
    DyadicTail μ := by
  intro s hs
  obtain ⟨t, ht, C, hC⟩ := hle s hs
  have ht' : Tendsto (fun n ↦ C * (√(2 ^ n) * excTail (ν n) t)) atTop (𝓝 0) := by
    simpa using (h t ht).const_mul C
  refine squeeze_zero (fun n ↦ mul_nonneg (Real.sqrt_nonneg _) (excTail_nonneg _ _))
    (fun n ↦ ?_) ht'
  rw [mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (hC n) (Real.sqrt_nonneg _)

lemma of_le_sum {ι : Type*} [Fintype ι] (ν : ι → ℕ → Measure ℝ) (w : ι → ℝ)
    {b : ℝ} (hb : 0 < b) (h : ∀ i, DyadicTail (ν i))
    (hle : ∀ n s, 0 < s → excTail (μ n) (s * b) ≤ ∑ i, w i * excTail (ν i n) s) :
    DyadicTail μ := by
  intro s hs
  have ht := div_pos hs hb
  have ht' : Tendsto (fun n ↦ ∑ i, w i * (√(2 ^ n) * excTail (ν i n) (s / b))) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun i _ ↦ (h i _ ht).const_mul (w i))
  refine squeeze_zero (fun n ↦ mul_nonneg (Real.sqrt_nonneg _) (excTail_nonneg _ _))
    (fun n ↦ ?_) ht'
  simp_rw [mul_left_comm (w _), ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  simpa only [div_mul_cancel₀ _ hb.ne'] using hle n _ ht

/-- Dyadic CLT scaling: if all rescaled laws are the same, the dyadic
tail condition follows from finite second moment. -/
lemma of_scaled {ρ : Measure ℝ} (hi : MemLp id 2 ρ)
    (h : ∀ n, (μ n).map (√(2 ^ n) * ·) = ρ) : DyadicTail μ := by
  intro s hs
  have ht : Tendsto (fun n : ℕ ↦ √((2 : ℝ) ^ n) * s) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))).atTop_mul_const hs
  refine ((tendsto_excTail hi).comp ht).congr fun n ↦ ?_
  change excTail ρ _ = _
  rw [← h n]
  simpa only [abs_of_nonneg (Real.sqrt_nonneg _)] using excTail_scale (μ n) (√(2 ^ n)) s

lemma scale (h : DyadicTail μ) {a : ℝ} (ha : a ≠ 0) :
    DyadicTail (fun n ↦ (μ n).map (a * ·)) := by
  refine h.of_le fun s hs ↦ ⟨s / |a|, div_pos hs (abs_pos.mpr ha), |a|, fun n ↦ ?_⟩
  have e := excTail_scale (μ n) a (s / |a|)
  rw [mul_div_cancel₀ _ (abs_ne_zero.mpr ha)] at e
  exact e.le

end DyadicTail

end OAI.NumberTheory.Langlands

/-!
## Dyadic triangular array CLT

For centered rows of length `2 ^ n` with variance sum tending to `v` and the
dyadic tail condition, convergence of characteristic functions of row sums.
-/

namespace OAI.NumberTheory.Langlands


namespace Gaussian

open Complex (I)

private lemma small {x : ℝ} (hx : |x| ≤ 1) :
    ‖Complex.exp (x * I) - (1 + x * I - ↑(x ^ 2 : ℝ) / 2)‖ ≤ |x| ^ 3 := by
  have h := Complex.exp_bound (x := x * I) (by simpa using hx) (show 0 < 3 by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial, mul_pow] at h
  push_cast
  rw [sub_eq_add_neg (1 + _), ← neg_div]
  exact h.trans (by linarith [pow_nonneg (abs_nonneg x) 3])

private lemma all_x (x : ℝ) :
    ‖Complex.exp (x * I) - (1 + x * I - ↑(x ^ 2 : ℝ) / 2)‖ ≤ 4 * x ^ 2 := by
  rcases le_total |x| 1 with hx | hx
  · refine (small hx).trans ?_
    rw [pow_succ, sq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg x)
  · refine (norm_sub_le ..).trans ?_
    have h := norm_sub_le ((1 : ℂ) + x * I) ((↑(x ^ 2 : ℝ) : ℂ) / 2)
    have k := norm_add_le (1 : ℂ) (x * I)
    rw [Complex.norm_exp_ofReal_mul_I]
    norm_num at h k ⊢
    nlinarith [sq_abs x]

private lemma bound {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (x : ℝ) :
    ‖Complex.exp (x * I) - (1 + x * I - ↑(x ^ 2 : ℝ) / 2)‖ ≤
      ε * x ^ 2 + 16 * (max (|x| - ε / 2) 0) ^ 2 := by
  rcases le_total |x| ε with hx | hx
  · refine (small (hx.trans hε')).trans ?_
    rw [pow_succ, sq_abs, mul_comm]
    exact (mul_le_mul_of_nonneg_right hx (sq_nonneg x)).trans
      (le_add_of_nonneg_right (by positivity))
  · refine (all_x x).trans ?_
    have : |x| ≤ 2 * max (|x| - ε / 2) 0 := by
      linarith [le_max_left (|x| - ε / 2) 0]
    have k := pow_le_pow_left₀ (abs_nonneg x) this 2
    rw [sq_abs] at k
    linarith [mul_nonneg hε.le (sq_nonneg x)]

lemma charFun_one_error {μ : Measure ℝ} (h : IsCenteredL2 μ)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) :
    ‖charFun μ 1 - (1 - ↑(variance id μ) / 2)‖ ≤
      ε * variance id μ + 16 * excTail μ (ε / 2) ^ 2 := by
  have := h.prob
  have he : Integrable (fun x : ℝ ↦ Complex.exp (x * I)) μ :=
    .of_bound (by fun_prop) 1 (ae_of_all _ fun _ ↦ (Complex.norm_exp_ofReal_mul_I _).le)
  have hx : Integrable (fun x : ℝ ↦ x * I) μ := h.integrable.ofReal.mul_const _
  have h1 : Integrable (fun x : ℝ ↦ 1 + x * I) μ := (integrable_const (1 : ℂ)).add hx
  have h2 : Integrable (fun x : ℝ ↦ (↑(x ^ 2 : ℝ) : ℂ) / 2) μ :=
    h.integrable_sq.ofReal.div_const (2 : ℂ)
  have hb := norm_integral_le_of_norm_le
    ((h.integrable_sq.const_mul ε).add ((integrable_excTail h.memLp (ε / 2)).const_mul 16))
    (ae_of_all _ (bound hε hε'))
  rw [integral_sub he, integral_sub h1 h2, integral_add (integrable_const _) hx,
    integral_const, integral_mul_const, integral_complex_ofReal, h.mean,
    integral_div, integral_complex_ofReal,
    integral_add' (h.integrable_sq.const_mul _) ((integrable_excTail h.memLp _).const_mul _),
    integral_const_mul, integral_const_mul] at hb
  rotate_left
  · exact h1.sub h2
  rw [charFun_apply_real, h.variance_eq, excTail_sq]
  simpa using hb

private lemma tendsto_pow {z : ℕ → ℂ} {t : ℂ}
    (hz : Tendsto (fun n ↦ 2 ^ n * (z n - 1)) atTop (𝓝 t)) :
    Tendsto (fun n ↦ z n ^ (2 ^ n)) atTop (𝓝 (Complex.exp t)) := by
  have hz1 : Tendsto z atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ (2 ^ n : ℂ)⁻¹) atTop (𝓝 0) := by
      simpa using
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).inv_tendsto_atTop.ofReal
    convert (h0.mul hz).add_const 1 using 1
    · ext n
      rw [inv_mul_cancel_left₀ (pow_ne_zero _ (by norm_num : (2 : ℂ) ≠ 0)), sub_add_cancel]
    · simp
  have hd := Complex.hasDerivAt_log (z := 1) (by simp)
  have hs : Tendsto (fun n ↦ dslope Complex.log 1 (z n)) atTop (𝓝 1) := by
    simpa [hd.deriv, Function.comp_def] using
      (continuousAt_dslope_same.mpr hd.differentiableAt).tendsto.comp hz1
  have ht : Tendsto (fun n ↦ 2 ^ n * Complex.log (z n)) atTop (𝓝 t) := by
    rw [← mul_one t]
    refine (hz.mul hs).congr fun n ↦ ?_
    rw [mul_assoc, ← smul_eq_mul (z n - 1), sub_smul_dslope, Complex.log_one, sub_zero]
  refine ((Complex.continuous_exp.tendsto _).comp ht).congr' ?_
  filter_upwards [hz1.eventually_ne one_ne_zero] with n hn
  rw [Function.comp_apply, show (2 ^ n : ℂ) = ↑(2 ^ n : ℕ) by simp,
    Complex.exp_nat_mul, Complex.exp_log hn]

private lemma clt_one {μ : ℕ → Measure ℝ} (hm : ∀ n, IsCenteredL2 (μ n))
    (ht : DyadicTail μ) {v : ℝ}
    (hv : Tendsto (fun n ↦ 2 ^ n * variance id (μ n)) atTop (𝓝 v)) :
    Tendsto (fun n ↦ charFun (μ n) 1 ^ (2 ^ n)) atTop (𝓝 (Complex.exp (-v / 2))) := by
  have he : Tendsto
      (fun n ↦ 2 ^ n * (charFun (μ n) 1 - (1 - ↑(variance id (μ n)) / 2)))
      atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_
    have : Tendsto (fun ε ↦ ε * v) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (s := Set.Ioi (0 : ℝ))
          (show Tendsto (fun x : ℝ ↦ x) (𝓝 0) (𝓝 0) from tendsto_id)).mul_const v
    obtain ⟨ε, hε, hε', hε''⟩ := ((this.eventually (gt_mem_nhds hδ)).and
      (show ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε ≤ 1 from Ioc_mem_nhdsGT zero_lt_one)).exists
    change ε * v < δ at hε
    have hv' := (hv.const_mul ε).add
      ((DyadicTail.iff_sq.mp ht (ε / 2) (by positivity)).const_mul 16)
    rw [mul_zero, add_zero] at hv'
    filter_upwards [hv'.eventually (gt_mem_nhds hε)] with n hn
    rw [dist_zero_right, norm_mul, norm_pow, Complex.norm_ofNat]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (charFun_one_error (hm n) hε' hε'')
      (by positivity)) ?_
    rw [mul_add, mul_left_comm _ ε, mul_left_comm _ 16]
    exact hn
  refine tendsto_pow ?_
  have hg := he.sub (hv.ofReal.div_const 2)
  rw [zero_sub, ← neg_div] at hg
  refine hg.congr (fun n ↦ ?_)
  push_cast
  ring

/-- Characteristic function limit for rows of length `2 ^ n`. -/
lemma dyadic_clt {μ : ℕ → Measure ℝ} (hm : ∀ n, IsCenteredL2 (μ n))
    (ht : DyadicTail μ) {v : ℝ}
    (hv : Tendsto (fun n ↦ 2 ^ n * variance id (μ n)) atTop (𝓝 v)) (t : ℝ) :
    Tendsto (fun n ↦ charFun (μ n) t ^ (2 ^ n))
      atTop (𝓝 (charFun (gaussianReal 0 v.toNNReal) t)) := by
  by_cases h : t = 0
  · have hp := fun n ↦ (hm n).prob
    subst t
    simp
  have hv0 : 0 ≤ v := ge_of_tendsto' hv (fun n ↦
    mul_nonneg (by positivity) (variance_nonneg _ _))
  have hv' : Tendsto (fun n ↦ 2 ^ n * variance id ((μ n).map (t * ·)))
      atTop (𝓝 (t ^ 2 * v)) :=
    (hv.const_mul (t ^ 2)).congr (fun n ↦ by rw [IsCenteredL2.variance_scale, mul_left_comm])
  have e : charFun (gaussianReal 0 v.toNNReal) t = Complex.exp (-↑(t ^ 2 * v) / 2) := by
    rw [charFun_gaussianReal]
    congr 1
    rw [show (v.toNNReal : ℂ) = v from congrArg Complex.ofReal (Real.coe_toNNReal _ hv0)]
    push_cast
    ring
  rw [e]
  simpa [charFun_map_mul] using clt_one (fun n ↦ (hm n).scale t) (ht.scale h) hv'

end Gaussian

end OAI.NumberTheory.Langlands

/-!
## Gaussianity criterion along iterated convolution roots

For a chain of centered L² square roots, all laws are Gaussian if and only
if the dyadic tail condition holds.
-/

namespace OAI.NumberTheory.Langlands


lemma Gaussian.mgf_conv (μ ν : Measure ℝ) [SFinite μ] [SFinite ν] (t : ℝ) :
    mgf id (μ ∗ ν) t = mgf id μ t * mgf id ν t := by
  change (∫ x, Real.exp (t * x) ∂((μ.prod ν).map (fun x ↦ x.1 + x.2))) = _
  rw [integral_map (by fun_prop) (by fun_prop)]
  simp_rw [mul_add, Real.exp_add]
  exact integral_prod_mul (fun x ↦ Real.exp (t * x)) (fun x ↦ Real.exp (t * x))

namespace SquareChain

variable {μ : ℕ → Measure ℝ}

lemma charFun_pow (h : SquareChain μ) (hp : ∀ n, IsProbabilityMeasure (μ n))
    (n : ℕ) (t : ℝ) :
    charFun (μ n) t ^ (2 ^ n) = charFun (μ 0) t := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', pow_mul, sq, ← charFun_conv, ← h.conv_eq n, ih]

lemma mgf_pow (h : SquareChain μ) (hp : ∀ n, IsProbabilityMeasure (μ n))
    (n : ℕ) (t : ℝ) :
    mgf id (μ n) t ^ (2 ^ n) = mgf id (μ 0) t := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', pow_mul, sq, ← Gaussian.mgf_conv, ← h.conv_eq n, ih]

lemma variance_dyadic (h : SquareChain μ) (hm : ∀ n, IsCenteredL2 (μ n)) (n : ℕ) :
    2 ^ n * variance id (μ n) = variance id (μ 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := (hm (n + 1)).prob
    rw [pow_succ, mul_assoc, two_mul, ← (hm _).variance_conv (hm _), ← h.conv_eq n, ih]

lemma map_sqrt_of_eq (h : SquareChain μ) (hp : ∀ n, IsProbabilityMeasure (μ n))
    {v : ℝ≥0} (hg : μ 0 = gaussianReal 0 v) (n : ℕ) :
    (μ n).map (√(2 ^ n) * ·) = μ 0 := by
  rw [hg]
  refine Gaussian.map_eq_of_mgf (by fun_prop) (fun t ↦ ?_)
  have e : mgf (√(2 ^ n) * ·) (μ n) t = mgf id (μ n) (t * √(2 ^ n)) := by
    simp [mgf, mul_assoc]
  rw [e]
  apply pow_left_inj₀ (mgf_nonneg) (Real.exp_pos _).le (show 2 ^ n ≠ (0 : ℕ) by positivity) |>.mp
  rw [h.mgf_pow hp, hg, mgf_id_gaussianReal, ← Real.exp_nat_mul]
  dsimp only
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  push_cast
  ring_nf

lemma map_sqrt (h : SquareChain μ) (hm : ∀ n, IsCenteredL2 (μ n))
    (hg : IsGaussian (μ 0)) (n : ℕ) :
    (μ n).map (√(2 ^ n) * ·) = μ 0 :=
  h.map_sqrt_of_eq (fun n ↦ (hm n).prob) ((hm 0).eq_gaussian hg) n

lemma gaussian_of_zero (h : SquareChain μ) (hm : ∀ n, IsCenteredL2 (μ n))
    (hg : IsGaussian (μ 0)) (n : ℕ) : IsGaussian (μ n) := by
  let a := √(2 ^ n)
  have ha : a ≠ 0 := by unfold a; positivity
  have e : (μ 0).map (a⁻¹ * ·) = μ n := by
    conv_lhs => rw [← h.map_sqrt hm hg n]
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    change (μ n).map (fun x ↦ a⁻¹ * (a * x)) = _
    simp [ha]
  rw [← e, (hm 0).eq_gaussian hg, gaussianReal_map_const_mul]
  infer_instance

lemma dyadicTail (h : SquareChain μ) (hm : ∀ n, IsCenteredL2 (μ n))
    (hg : IsGaussian (μ 0)) : DyadicTail μ :=
  .of_scaled (hm 0).memLp (h.map_sqrt hm hg)

lemma gaussian_of_tail (h : SquareChain μ) (hm : ∀ n, IsCenteredL2 (μ n))
    (ht : DyadicTail μ) (n : ℕ) : IsGaussian (μ n) := by
  apply h.gaussian_of_zero hm
  have hp := fun n ↦ (hm n).prob
  have e : μ 0 = gaussianReal 0 (variance id (μ 0)).toNNReal := by
    refine Measure.ext_of_charFun (funext fun t ↦ tendsto_nhds_unique ?_
      (Gaussian.dyadic_clt hm ht ?_ t))
    · simp only [h.charFun_pow hp]
      exact tendsto_const_nhds
    · simp only [h.variance_dyadic hm]
      exact tendsto_const_nhds
  rw [e]
  infer_instance

end SquareChain

end OAI.NumberTheory.Langlands
