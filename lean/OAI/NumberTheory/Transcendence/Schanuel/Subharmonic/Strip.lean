module

public import OAI.Analysis.Harmonic.CircleMeasure
import OAI.Analysis.Harmonic.Poisson
import OAI.NumberTheory.Transcendence.Geo.An.Hadamard
import Mathlib.Analysis.Complex.OpenMapping

/-!
# Disk maps concentrated on the sides of a strip

`exists_strip` prescribes center value t and boundary real part in [0,1],
with real part belonging **exactly** to {0,1} except on a set with small continuous majorant.
Uses Schwarz integral boundary continuity for Lipschitz data.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Subharmonic

open Set Metric Real Filter InnerProductSpace MeasureTheory
open scoped Topology NNReal OAI.Analysis.Harmonic

public instance : NullSingletonClass OAI.Analysis.Harmonic.circleMeasure := by
  have : Nontrivial Circle := ⟨1, -1, fun h => by
    have := congrArg (fun z : Circle => (z : ℂ)) h
    norm_num at this⟩
  infer_instance

local notation "μ" => OAI.Analysis.Harmonic.circleMeasure
local notation "D" => closedBall (0 : ℂ) 1
local notation "B" => ball (0 : ℂ) 1

variable {f : ℂ → ℝ} {z : ℂ}
local notation "K" => herglotzRieszKernel 0

private lemma denom (hz : z ∈ B) (w : Circle) : (w : ℂ) - z ≠ 0 :=
  sub_ne_zero.mpr <| by
    rintro rfl
    exact (mem_ball_zero_iff.mp hz).ne (Circle.norm_coe _)

private lemma kcont (hz : z ∈ B) : Continuous (fun w : Circle => K z w) := by
  simp only [herglotzRieszKernel_def, sub_zero]
  fun_prop (disch := exact denom hz)

private lemma analytic (hf : Continuous f) :
    AnalyticOnNhd ℂ (fun z => ∫ w : Circle, K z w * f w ∂μ) B := by
  simp_rw [OAI.Analysis.Harmonic.integral_circleMeasure, herglotzRieszKernel_def, sub_zero]
  intro z hz
  apply AnalyticAt.const_smul
  apply Analytic.analyticAt_intervalIntegral (isOpen_ball.mem_nhds hz)
  · unfold Function.uncurry
    refine ContinuousOn.mul (ContinuousOn.div (by fun_prop) (by fun_prop)
      (fun _ hp => denom hp.1 _)) ?_
    exact (Complex.continuous_ofReal.comp (hf.comp (by fun_prop))).continuousOn
  · intro y hy t _
    fun_prop (disch := exact denom hy _)

private lemma k_zero (w : Circle) : K 0 w = 1 := by
  simp [herglotzRieszKernel_def]

private lemma kavg (hz : z ∈ B) : ∫ w : Circle, K z w ∂μ = 1 := by
  let g z := ∫ w : Circle, K z w ∂μ
  have hg : AnalyticOnNhd ℂ g B := by
    simpa [g] using analytic (f := fun _ => 1) continuous_const
  rcases hg.is_constant_or_isOpen (convex_ball ..).isPreconnected with ⟨x, hx⟩|ho
  · refine (hx z hz).trans ((hx 0 (mem_ball_self zero_lt_one)).symm.trans ?_)
    simp [g, k_zero]
  · have hr (x) (hx : x ∈ B) : (g x).re = 1 := by
      have hh : HarmonicContOnCl (fun _ : ℂ => (1 : ℝ)) B :=
        HarmonicOnNhd.harmonicContOnCl (fun _ _ => harmonicAt_const _)
      have he := hh.circleAverage_re_herglotzRieszKernel_smul hx
      rw [OAI.Analysis.Harmonic.avg_eq_integral_one] at he
      simp only [Pi.smul_apply', Function.comp_apply, smul_eq_mul, mul_one] at he
      exact (integral_re ((kcont hx).integrable_of_hasCompactSupport
        (.of_compactSpace _))).symm.trans he
    have he : Complex.re '' (g '' B) = {1} := by
      rw [← image_comp]
      exact subset_antisymm (image_subset_iff.mpr fun x hx => hr x hx)
        (singleton_subset_iff.mpr ⟨z, hz, hr z hz⟩)
    have hop := Complex.isOpenMap_re _ (ho _ Subset.rfl isOpen_ball)
    rw [he] at hop
    exact (not_isOpen_singleton 1 hop).elim

/-- Schwarz integral extension for Lipschitz real data (given globally). -/
public theorem schwarz {L : ℝ≥0} (hf : LipschitzWith L f) :
    ∃ g : ℂ → ℂ, ContinuousOn g D ∧ AnalyticOnNhd ℂ g B ∧
      g 0 = ↑(∫ w : Circle, f w ∂μ) ∧ ∀ w : Circle, (g w).re = f w := by
  let p (z : ℂ) (w : Circle) := K z w * ((f w : ℂ) - f z)
  let g z : ℂ := f z + ∫ w, p z w ∂μ
  have hc := hf.continuous
  have hmeas z : AEStronglyMeasurable (p z) μ := by
    unfold p
    simp only [herglotzRieszKernel_def]
    have := hc.measurable
    apply Measurable.aestronglyMeasurable
    fun_prop
  have bound (z : ℂ) (hz : z ∈ D) : ∀ᵐ w ∂μ, ‖p z w‖ ≤ 2 * L := by
    refine Eventually.of_forall fun w => ?_
    by_cases e : (w : ℂ) = z
    · simp [p, e]
    have hpos := norm_pos_iff.mpr (sub_ne_zero.mpr e)
    simp only [p, herglotzRieszKernel_def, sub_zero, norm_mul, norm_div, div_mul_eq_mul_div]
    rw [div_le_iff₀ hpos, mul_assoc, ← dist_eq_norm_sub, ← dist_eq_norm_sub,
      Complex.isometry_ofReal.dist_eq]
    exact mul_le_mul ((norm_add_le ..).trans (by
      rw [Circle.norm_coe]
      linarith [mem_closedBall_zero_iff.mp hz])) (hf.dist_le_mul _ _) dist_nonneg (by norm_num)
  have eqn (z : ℂ) (hz : z ∈ B) : g z = ∫ w : Circle, K z w * f w ∂μ := by
    simp only [g, p, mul_sub]
    rw [integral_sub, integral_mul_const, kavg hz, one_mul, add_sub_cancel]
    · exact ((kcont hz).mul (by fun_prop)).integrable_of_hasCompactSupport (.of_compactSpace _)
    · exact ((kcont hz).mul continuous_const).integrable_of_hasCompactSupport (.of_compactSpace _)
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · refine (Complex.continuous_ofReal.comp hc).continuousOn.add fun z hz =>
      continuousWithinAt_of_dominated (Eventually.of_forall hmeas)
        (eventually_mem_nhdsWithin.mono bound) (integrable_const _) ?_
    have hne : ∀ᵐ w : Circle ∂μ, (w : ℂ) ≠ z := by
      simp only [ae_iff, ne_eq, not_not]
      exact (show {w : Circle | (w : ℂ) = z}.Subsingleton from
        fun _ (h₁ : _ = _) _ (h₂ : _ = _) => Subtype.ext (h₁.trans h₂.symm)).measure_zero μ
    filter_upwards [hne] with w hw
    unfold p
    simp only [herglotzRieszKernel_def, sub_zero]
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := exact sub_ne_zero.mpr hw)
  · intro z hz
    exact (analytic hc z hz).congr
      (eventually_mem_set.mpr (isOpen_ball.mem_nhds hz) |>.mono fun x hx => (eqn x hx).symm)
  · simp [eqn 0 (mem_ball_self zero_lt_one), k_zero, integral_complex_ofReal]
  · intro w
    have he (v : Circle) : (p w v).re = 0 := by
      have : (K w v).re = 0 := by
        change (Complex.re ∘ K w) v = 0
        rw [← poissonKernel_eq_re_herglotzRieszKernel]
        simp [poissonKernel_def]
      simp [p, this]
    have hp := integral_re (Integrable.of_bound (hmeas _) _
      (bound w (sphere_subset_closedBall w.property)))
    simp [he] at hp
    simp [g, hp.symm]

private lemma ae_re_ne (a : ℝ) : ∀ᵐ w : Circle ∂μ, (w : ℂ).re ≠ a := by
  simp only [ae_iff, ne_eq, not_not]
  apply Set.Finite.measure_zero
  rcases (show Set Circle from {w | (w : ℂ).re = a}).eq_empty_or_nonempty with h|⟨v, hv⟩
  · exact finite_empty.subset h.le
  refine ((finite_singleton v⁻¹).insert v).subset ?_
  intro w hw
  have hr : (w : ℂ).re = (v : ℂ).re := hw.trans hv.symm
  have hn : Complex.normSq w = Complex.normSq v := by
    simp [Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, hr, add_right_inj, ← sq] at hn
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hn with hi|hi
  · exact .inl (Subtype.ext (Complex.ext hr hi))
  · right
    apply mem_singleton_iff.mpr
    apply Subtype.ext
    rw [Circle.coe_inv_eq_conj]
    exact Complex.ext hr hi

private def clip (x : ℝ) := max 0 (min x 1)

private lemma clip_mem (x : ℝ) : clip x ∈ Icc 0 1 :=
  ⟨le_max_left .., max_le zero_le_one (min_le_right ..)⟩

private lemma clip_low {x : ℝ} (h : x ≤ 0) : clip x = 0 :=
  max_eq_left ((min_le_left ..).trans h)

private lemma clip_high {x : ℝ} (h : 1 ≤ x) : clip x = 1 := by
  simp [clip, min_eq_right h]

private lemma choose_threshold {t : ℝ} (ht : t ∈ Icc 0 1)
    {N : ℝ} (hN : 1 ≤ N) :
    ∃ a ∈ Icc (-2) 2, (∫ w : Circle, clip (N * ((w : ℂ).re - a)) ∂μ) = t := by
  let F a (w : Circle) := clip (N * ((w : ℂ).re - a))
  have hc : Continuous (fun a => ∫ w, F a w ∂μ) := by
    have := continuous_parametric_integral_of_continuous («μ» := OAI.Analysis.Harmonic.circleMeasure) (f := F)
      (by unfold F clip Function.uncurry; fun_prop) isCompact_univ
    simpa using this
  have hL (w : Circle) : F (-2) w = 1 :=
    clip_high <| one_le_mul_of_one_le_of_one_le hN (by
      have := (abs_le.mp (Complex.abs_re_le_norm w)).1
      rw [Circle.norm_coe] at this
      linarith)
  have hR (w : Circle) : F 2 w = 0 :=
    clip_low <| mul_nonpos_of_nonneg_of_nonpos (by linarith) (by
      have := Complex.re_le_norm w
      rw [Circle.norm_coe] at this
      linarith)
  exact intermediate_value_Icc' (show (-2 : ℝ) ≤ 2 by norm_num) hc.continuousOn
    (show t ∈ Icc _ _ by simpa [hL, hR])

private def debt (N a : ℝ) : C(Circle, ℝ) :=
  ⟨fun w => clip (2 - N * |(w : ℂ).re - a|), by unfold clip; fun_prop⟩

private lemma small_debt {t : ℝ} (ht : t ∈ Icc 0 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℝ, 0 ≤ N ∧ ∃ a : ℝ,
      (∫ w : Circle, clip (N * ((w : ℂ).re - a)) ∂μ) = t ∧
      (∫ w, debt N a w ∂μ) < ε := by
  let N (n : ℕ) := (n : ℝ) + 1
  have hN n : 1 ≤ N n := le_add_of_nonneg_left (by positivity)
  choose a ha ht' using fun n => choose_threshold ht (hN n)
  obtain ⟨b, _, d, hd, hab⟩ := isCompact_Icc.tendsto_subseq ha
  have hd' : Tendsto (N ∘ d) atTop atTop :=
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).comp hd.tendsto_atTop
  have h : Tendsto (fun i => ∫ w, debt (N (d i)) (a (d i)) w ∂μ) atTop
      (𝓝 (∫ _ : Circle, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun _ => Continuous.aestronglyMeasurable (ContinuousMap.continuous _))
      (integrable_const _) (fun i => Eventually.of_forall fun w => ?_) ?_
    · simp only [debt, ContinuousMap.coe_mk, Real.norm_of_nonneg (clip_mem _).1]
      exact (clip_mem _).2
    · filter_upwards [ae_re_ne b] with w hw
      apply tendsto_const_nhds.congr'
      have htop := hd'.atTop_mul_pos (abs_pos.mpr (sub_ne_zero.mpr hw))
        (hab.const_sub _).abs
      filter_upwards [htop.eventually (eventually_ge_atTop 2)] with i hi
      exact (clip_low (sub_nonpos.mpr hi)).symm
  rw [integral_zero] at h
  obtain ⟨i, hi⟩ := (h.eventually_lt_const hε).exists
  exact ⟨_, zero_le_one.trans (hN (d i)), _, ht' (d i), hi⟩

public theorem exists_strip {t : ℝ} (ht : t ∈ Icc 0 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℂ → ℂ, ContinuousOn g D ∧ AnalyticOnNhd ℂ g B ∧
      g 0 = t ∧ (∀ z ∈ D, (g z).re ∈ Icc 0 1) ∧
      ∃ δ : C(Circle, ℝ), (∀ z : Circle, δ z ∈ Icc 0 1 ∧
        ((g z).re = 0 ∨ (g z).re = 1 ∨ δ z = 1)) ∧ (∫ z, δ z ∂μ) < ε := by
  obtain ⟨N, hN, a, ht', hsmall⟩ := small_debt ht hε
  obtain ⟨g, hc, ha, h0, he⟩ := schwarz (f := fun z => clip (N * (z.re - a)))
    ((LipschitzWith.const _).max
      (((lipschitzWith_smul N).comp
        (Complex.reCLM.lipschitzWith.sub (.const a))).min (.const _)))
  refine ⟨g, hc, ha, by rw [h0, ht'], ?_, debt N a, ?_, hsmall⟩
  · have hs (z) (hz : z ∈ sphere (0 : ℂ) 1) : (g z).re ∈ Icc 0 1 := by
      rw [show (g z).re = _ from he ⟨z, hz⟩]
      exact clip_mem _
    have hi : HarmonicOnNhd (fun z => (g z).re) (interior D) := by
      rw [interior_closedBall _ one_ne_zero]
      exact fun z hz => (ha z hz).harmonicAt_re
    have hr := Complex.continuous_re.comp_continuousOn hc
    intro z hz
    exact ⟨neg_nonpos.mp ((OAI.Analysis.Harmonic.Subharmonic.harmonic hr.neg hi.neg).le_const_closedBall zero_lt_one
      (fun z hz => neg_nonpos.mpr (hs z hz).1) z hz),
      (OAI.Analysis.Harmonic.Subharmonic.harmonic hr hi).le_const_closedBall zero_lt_one
        (fun z hz => (hs z hz).2) z hz⟩
  · intro w
    refine ⟨clip_mem _, ?_⟩
    rw [he]
    rcases le_total ((w : ℂ).re - a) 0 with h|h
    · exact .inl (clip_low (mul_nonpos_of_nonneg_of_nonpos hN h))
    right
    rcases le_total 1 (N * ((w : ℂ).re - a)) with h'|h'
    · exact .inl (clip_high h')
    right
    exact clip_high (by rw [abs_of_nonneg h]; linarith)

end OAI.NumberTheory.Transcendence.Schanuel.Subharmonic

namespace OAI.NumberTheory.Transcendence.Schanuel

export Subharmonic (exists_strip schwarz)

end OAI.NumberTheory.Transcendence.Schanuel
