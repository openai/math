module

public import OAI.Yamabe.Sobolev.HartleyKernel
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

namespace OAI

/-!
# A one-sided inverse for gradients: symbol estimate

Fix a smooth amplitude supported on a compact set of inward directions in a
halfspace. Translate a function by `t v`, multiply by the amplitude at `v`, and
integrate over `v` and `0<t<1`. This operator gains one derivative and can
reconstruct a function locally from one-sided gradient data.

Here we estimate the cosine and sine multipliers. For fixed `t` the smooth
average kills frequencies ≫ 1/t by integration by parts. Integrating
`C/(1+t‖n‖)²` gives `C/(1+‖n‖)`.
-/

open Filter MeasureTheory Set
open scoped Topology Real ContDiff

noncomputable section
namespace Yamabe.Sobolev.Cone

variable {ι : Type*} [Fintype ι]

@[expose] public def phase (n : ι → ℤ) : (ι → ℝ) →L[ℝ] ℝ :=
  (2 * π) • ∑ i, (n i : ℝ) • ContinuousLinearMap.proj i

public lemma phase_apply (n : ι → ℤ) (v : ι → ℝ) :
    phase n v = 2 * π * ∑ i, (n i : ℝ) * v i := by
  simp [phase]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private def osc (f : (ι → ℝ) → F) (L : (ι → ℝ) →L[ℝ] ℝ) (a : ℝ) : F :=
  ∫ v, Real.cos (L v + a) • f v

variable {f : (ι → ℝ) → F}

private lemma osc_integrable (hc : Continuous f) (hk : HasCompactSupport f)
    (L : (ι → ℝ) →L[ℝ] ℝ) (a : ℝ) :
    Integrable (fun v => Real.cos (L v + a) • f v) :=
  ((Real.continuous_cos.comp (L.continuous.add continuous_const)).smul hc).integrable_of_hasCompactSupport
    (hk.smul_left (f := fun v => Real.cos (L v + a)))

private lemma osc_le (hc : Continuous f) (hk : HasCompactSupport f)
    (L : (ι → ℝ) →L[ℝ] ℝ) (a : ℝ) :
    ‖osc f L a‖ ≤ ∫ v, ‖f v‖ := by
  refine norm_integral_le_of_norm_le (hc.integrable_of_hasCompactSupport hk).norm ?_
  refine ae_of_all _ fun v => ?_
  rw [norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)

private lemma osc_ibp (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    (L : (ι → ℝ) →L[ℝ] ℝ) (a : ℝ) (w : ι → ℝ) :
    osc (fderiv ℝ f) L (a - π/2) w = - (L w • osc f L a) := by
  have hI := osc_integrable (hf.continuous_fderiv (by simp)) (hk.fderiv ℝ) L (a - π/2)
  let g := fun v => Real.cos (L v + (a - π/2))
  have hg v : HasFDerivAt g (Real.cos (L v + a) • L) v := by
    have h := ((L.hasFDerivAt (x := v)).add_const (a - π/2)).cos
    rw [← add_sub_assoc, Real.sin_sub_pi_div_two, neg_neg] at h
    exact h
  have he : (fun v => fderiv ℝ g v w • f v) =
      fun v => L w • Real.cos (L v + a) • f v := by
    ext v
    rw [(hg v).fderiv, smul_apply, smul_eq_mul, mul_comm, mul_smul]
  rw [osc, ContinuousLinearMap.integral_apply hI, osc, ← integral_smul, ← he]
  refine integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable ?_ ?_
    (osc_integrable hf.continuous hk L _) (fun v _ => (hg v).differentiableAt)
    (fun v _ => hf.differentiable (by simp) v)
  · rw [he]
    exact (osc_integrable hf.continuous hk L _).smul _
  · exact (ContinuousLinearMap.apply ℝ F w).integrable_comp hI

private lemma osc_step (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    (L : (ι → ℝ) →L[ℝ] ℝ) (a : ℝ) :
    ‖L‖ * ‖osc f L a‖ = ‖osc (fderiv ℝ f) L (a - π/2)‖ := by
  have h : osc (fderiv ℝ f) L (a - π/2) = -(L.smulRight (osc f L a)) :=
    ContinuousLinearMap.ext fun w => osc_ibp hf hk L a w
  rw [h, norm_neg, ContinuousLinearMap.norm_smulRight_apply]

private lemma osc_estimate (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L a, (1 + ‖L‖)^2 * ‖osc f L a‖ ≤ C := by
  refine ⟨2 * ((∫ v, ‖f v‖) + ∫ v, ‖fderiv ℝ (fderiv ℝ f) v‖),
    by positivity, fun L a => ?_⟩
  have hd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  calc
    _ ≤ 2 * (‖osc f L a‖ + ‖L‖ * (‖L‖ * ‖osc f L a‖)) := by
      linarith only [mul_nonneg (sq_nonneg (1-‖L‖)) (norm_nonneg (osc f L a))]
    _ ≤ _ := by
      rw [osc_step hf hk, osc_step hd (hk.fderiv ℝ)]
      gcongr
      · exact osc_le hf.continuous hk _ _
      · exact osc_le (hd.continuous_fderiv (by simp)) ((hk.fderiv ℝ).fderiv ℝ) _ _

private lemma phase_lower (n : ι → ℤ) : ‖n‖ ≤ ‖phase n‖ := by
  classical
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  have h := (phase n).le_opNorm (Pi.single i 1)
  simp [phase_apply, Pi.single_apply, Pi.norm_single, abs_of_pos Real.pi_pos] at h
  rw [Int.norm_eq_abs]
  exact (le_mul_of_one_le_left (abs_nonneg _) (show 1 ≤ 2 * π by linarith [Real.two_le_pi])).trans h

private lemma integrate_decay {R C : ℝ} (hR : 0 ≤ R) (g : ℝ → F)
    (hg : ∀ t ∈ Ioc (0 : ℝ) 1, (1 + t * R)^2 * ‖g t‖ ≤ C) :
    (1 + R) * ‖∫ t in Ioc (0 : ℝ) 1, g t‖ ≤ C := by
  have hn t (ht : t ∈ uIcc (0 : ℝ) 1) : 0 < 1 + t*R := by
    rw [uIcc_of_le zero_le_one] at ht
    exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ht.1 hR)
  have hi : IntervalIntegrable (fun t => C / (1+t*R)^2) volume 0 1 :=
    ContinuousOn.intervalIntegrable (continuousOn_const.div (by fun_prop)
      (fun t ht => pow_ne_zero _ (hn t ht).ne'))
  have hd t (ht : t ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (fun t => C*t / (1+t*R)) (C / (1+t*R)^2) t := by
    convert! ((hasDerivAt_id' t).const_mul C).div
      (((hasDerivAt_id' t).mul_const R).const_add 1) (hn t ht).ne' using 1
    ring
  rw [← le_div_iff₀' (by positivity)]
  calc
    _ ≤ ∫ t in Ioc (0 : ℝ) 1, C / (1+t*R)^2 := norm_integral_le_of_norm_le hi.1 (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have : 0 < t := ht.1
      exact (le_div_iff₀' (by positivity)).mpr (hg t ht))
    _ = _ := by
      rw [← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
      simp

@[expose] public def measure (ι : Type*) [Fintype ι] : Measure (ℝ × (ι → ℝ)) :=
  (volume.restrict (Ioc 0 1)).prod volume

@[expose] public def carrier (f : (ι → ℝ) → F) (w : ℝ → ℝ) (z : ℝ × (ι → ℝ)) : F :=
  w z.1 • f z.2

@[expose] public def wave (n : ι → ℤ) (a : ℝ) (z : ℝ × (ι → ℝ)) : ℝ :=
  Real.cos (phase n (z.1 • z.2) + a)

@[expose] public def symbol (f : (ι → ℝ) → F) (w : ℝ → ℝ) (n : ι → ℤ) (a : ℝ) : F :=
  ∫ z, wave n a z • carrier f w z ∂measure ι

public structure KernelConditions (f : (ι → ℝ) → F) (w : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  compact : HasCompactSupport f
  weight : Continuous w
  bounded : ∀ t ∈ Ioc (0 : ℝ) 1, |w t| ≤ 1

variable {w : ℝ → ℝ}

public lemma KernelConditions.continuous (h : KernelConditions f w) : Continuous (carrier f w) :=
  (h.weight.comp continuous_fst).smul (h.smooth.continuous.comp continuous_snd)

public lemma wave_continuous (n : ι → ℤ) (a : ℝ) : Continuous (wave n a) := by
  unfold wave; fun_prop

public lemma KernelConditions.integrable (h : KernelConditions f w) :
    Integrable (carrier f w) (measure ι) :=
  (h.weight.intervalIntegrable 0 1).1.smul_prod
    (h.smooth.continuous.integrable_of_hasCompactSupport h.compact)

public lemma KernelConditions.wave_integrable (h : KernelConditions f w) (n : ι → ℤ) (a : ℝ) :
    Integrable (fun z => wave n a z • carrier f w z) (measure ι) :=
  h.integrable.mono ((wave_continuous n a).smul h.continuous).aestronglyMeasurable
    (ae_of_all _ fun _ => (norm_smul_le ..).trans
      (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)))

public lemma KernelConditions.estimate (h : KernelConditions f w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n a, (1 + ‖n‖) * ‖symbol f w n a‖ ≤ C := by
  obtain ⟨C, hC, hb⟩ := osc_estimate h.smooth h.compact
  refine ⟨C, hC, fun n a => ?_⟩
  rw [symbol, measure, integral_prod _ (h.wave_integrable n a)]
  refine integrate_decay (norm_nonneg _) _ (fun t ht => ?_)
  have ht0 : 0 < t := ht.1
  have he : (∫ v, wave n a (t, v) • carrier f w (t, v)) = w t • osc f (t • phase n) a := by
    rw [osc, ← integral_smul]
    apply integral_congr_ae
    refine ae_of_all _ fun v => ?_
    simp only [wave, carrier, map_smul, smul_apply]
    exact smul_comm ..
  rw [he, norm_smul]
  specialize hb (t • phase n) a
  rw [norm_smul, Real.norm_of_nonneg ht0.le] at hb
  refine le_trans ?_ hb
  gcongr
  · exact phase_lower n
  · exact mul_le_of_le_one_left (norm_nonneg _) (h.bounded t ht)

/-! ### Multiplier identity on absolutely summable series -/

open Manifolds

@[expose] public def shift (x : UnitAddTorus ι) (z : ℝ × (ι → ℝ)) : UnitAddTorus ι :=
  x + torusQuotient (z.1 • z.2)

omit [Fintype ι] in
public lemma continuous_shift (x : UnitAddTorus ι) : Continuous (shift x) := by
  unfold shift; fun_prop

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {k : (ι → ℝ) → (E →L[ℝ] F)}

private lemma integral_wave (h : KernelConditions k w) (x : UnitAddTorus ι)
    (n : ι → ℤ) (b : E) :
    (∫ z, carrier k w z (cas n (shift x z) • b) ∂measure ι) =
      cas n x • symbol k w n 0 b + cas (-n) x • symbol k w n (-(π/2)) b := by
  have hi a := h.wave_integrable n a
  have hj (s a : ℝ) : Integrable (fun z => s • (wave n a z • carrier k w z) b) (measure ι) :=
    ((ContinuousLinearMap.apply ℝ F b).integrable_comp (hi a)).smul s
  rw [symbol, symbol, ContinuousLinearMap.integral_apply (hi _),
    ContinuousLinearMap.integral_apply (hi _), ← integral_smul, ← integral_smul,
    ← integral_add (hj _ _) (hj _ _)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [map_smul, shift, cas_add_twrap]
  simp only [smul_apply, wave, ← sub_eq_add_neg, Real.cos_sub_pi_div_two, add_zero,
    phase_apply, add_smul, mul_smul]

/-- Multiplier action. `c` and `s` are synthesis of diagonal cosine part
and reflected sine part at `x`. -/
public lemma KernelConditions.synthesis (h : KernelConditions k w) (x : UnitAddTorus ι)
    {a : (ι → ℤ) → E}
    (ha : Summable (fun n => ‖a n‖))
    {u : UnitAddTorus ι → E} (hu : ∀ y, HasSum (fun n => cas n y • a n) (u y))
    {c s : F}
    (hc : HasSum (fun n => cas n x • symbol k w n 0 (a n)) c)
    (hs : HasSum (fun n => cas n x • symbol k w (-n) (-(π/2)) (a (-n))) s) :
    c + s = ∫ z, carrier k w z (u (shift x z)) ∂measure ι := by
  have hs' : HasSum (fun n => cas (-n) x • symbol k w n (-(π/2)) (a n)) s :=
    ((Equiv.neg _).hasSum_iff.mpr hs).congr_fun (fun n => by simp)
  have hsum : HasSum (fun n => ∫ z, carrier k w z (cas n (shift x z) • a n) ∂measure ι)
      (c + s) :=
    (hc.add hs').congr_fun fun n => integral_wave h x n _
  refine hsum.unique (hasSum_integral_of_dominated_convergence
    (fun n z => ‖carrier k w z‖ * (2 * ‖a n‖)) ?_ ?_ ?_ ?_ ?_)
  · exact fun n => (h.continuous.clm_apply
      (((continuous_cas n).comp (continuous_shift x)).smul continuous_const)).aestronglyMeasurable
  · refine fun n => ae_of_all _ fun z => ((carrier k w z).le_opNorm _).trans ?_
    rw [norm_smul]
    gcongr
    exact abs_cas_le ..
  · exact ae_of_all _ fun _ => (ha.mul_left _).mul_left _
  · simp_rw [tsum_mul_left]
    exact h.integrable.norm.mul_const _
  · exact ae_of_all _ fun z => (carrier k w z).hasSum (hu _)

/-! ### FTC along rays -/

private lemma KernelConditions.integrable_apply (h : KernelConditions k w) (x : UnitAddTorus ι)
    {u : UnitAddTorus ι → E} (hu : Continuous u) :
    Integrable (fun z => carrier k w z (u (shift x z))) (measure ι) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hu.continuousOn
  refine (h.integrable.norm.mul_const C).mono'
    (h.continuous.clm_apply (hu.comp (continuous_shift x))).aestronglyMeasurable
    (ae_of_all _ fun z => ((carrier k w z).le_opNorm _).trans ?_)
  exact mul_le_mul_of_nonneg_left (hC _ trivial) (norm_nonneg _)

public structure Bump (η : (ι → ℝ) → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ η
  compact : HasCompactSupport η
  integral : ∫ v, η v = 1

variable {η : (ι → ℝ) → ℝ}

variable (E) in
@[expose] public def valAmp (η : (ι → ℝ) → ℝ) (v : ι → ℝ) : E →L[ℝ] E :=
  η v • ContinuousLinearMap.id ℝ E

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

@[expose] public def gradAmp (L : (ι → ℝ) →L[ℝ] D →L[ℝ] E)
    (η : (ι → ℝ) → ℝ) (v : ι → ℝ) : D →L[ℝ] E := η v • L v

variable (E) in
public lemma Bump.val (h : Bump η) : KernelConditions (valAmp E η) (fun _ => 1) where
  smooth := h.smooth.smul contDiff_const
  compact := h.compact.smul_right (f' := fun _ => ContinuousLinearMap.id ℝ E)
  weight := continuous_const
  bounded := by simp

public lemma Bump.grad (h : Bump η) (L : (ι → ℝ) →L[ℝ] D →L[ℝ] E) :
    KernelConditions (gradAmp L η) (fun t => t - 1) where
  smooth := h.smooth.smul L.contDiff
  compact := h.compact.smul_right (f' := L)
  weight := continuous_id'.sub continuous_const
  bounded t ht := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩

private lemma ray [CompleteSpace E] {U d : ℝ → E} (hU : Continuous U) (hD : Continuous d)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt U (d t) t) :
    (∫ t in Ioc (0 : ℝ) 1, (t-1) • d t + U t) = U 0 := by
  rw [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => (t-1) • U t)]
  · simp
  · rw [uIcc_of_le zero_le_one]
    intro t ht
    simpa using! ((hasDerivAt_id' t).sub_const 1).smul (hd t ht)
  · exact (((continuous_id'.sub continuous_const).smul hD).add hU).intervalIntegrable _ _

public lemma Bump.recover [CompleteSpace E] (h : Bump η)
    (L : (ι → ℝ) →L[ℝ] D →L[ℝ] E) (x : UnitAddTorus ι)
    {u : UnitAddTorus ι → E} {g : UnitAddTorus ι → D}
    (hu : Continuous u) (hg : Continuous g)
    (hd : ∀ v, η v ≠ 0 → ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s => u (shift x (s, v))) (L v (g (shift x (t, v)))) t) :
    (∫ z, carrier (gradAmp L η) (fun t => t-1) z (g (shift x z)) ∂measure ι) +
    (∫ z, carrier (valAmp E η) (fun _ => 1) z (u (shift x z)) ∂measure ι)
    = u x := by
  have hi := (h.grad L).integrable_apply x hg
  have hj := (h.val E).integrable_apply x hu
  rw [← integral_add hi hj, measure, integral_prod_symm]
  swap; · exact hi.add hj
  have hi' : (∫ v, η v • u x) = u x := by rw [integral_smul_const, h.integral, one_smul]
  refine Eq.trans ?_ hi'
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only [carrier, gradAmp, valAmp, smul_apply, ContinuousLinearMap.id_apply, one_smul]
  simp_rw [show ∀ (t : ℝ) (b : E), (t-1) • η v • b = η v • (t-1) • b from
    fun _ _ => smul_comm .., ← smul_add]
  rw [integral_smul]
  by_cases hv : η v = 0
  · simp [hv]
  · have hc : Continuous (fun s => shift x (s, v)) :=
      (continuous_shift x).comp (continuous_id.prodMk continuous_const)
    have hr := ray (hu.comp hc) ((L v).continuous.comp (hg.comp hc)) (hd v hv)
    simpa [Function.comp_def, shift] using congrArg (η v • ·) hr

end Yamabe.Sobolev.Cone

end

end OAI
