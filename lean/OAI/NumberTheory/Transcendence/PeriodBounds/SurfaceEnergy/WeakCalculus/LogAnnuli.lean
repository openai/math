module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus.Quasisymmetry
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import OAI.NumberTheory.Transcendence.Arcs.Surface.Riemann
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Logarithmic bands

Change of variables, log cutoff and resistance on the plane.

* `ink` is the density ‖Df‖². `band_integral` is the exp log-polar integral
  substitution formula. We use it for energy both ways.
* `CapacityEstimate` via good circles and rays. A good circle has oscillation squared at
  most τ times total energy; exists within any given interval of log radii of
  width ≥ 1. Likewise a good ray within log radii [a,b] with (b-a) in place of τ.
  Both by Fubini in log-polar coordinates. To connect sets from the statement of
  `CapacityEstimate` use five pieces: small circle, ray, large circle, ray, small circle.
* `cutoff_log`: across log radii [a,b], interpolate from 1 to 0 smoothly, energy
  at most const/(b-a).
* `qs_ink`: get the quasisymmetry estimate just using energy distortion.
  Indeed if the target ratio (dist x y : dist x z in image coordinates) is
  large, we can cheaply separate levels by log cutoff on target. Yet the
  pullback has to separate continua in the source, which puts a lower
  bound on cost in terms of the source ratio.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus

open Set Filter MeasureTheory Topology

open Metric
open scoped Real ContDiff
open intervalIntegral

@[expose] def band (c : ℂ) (a b : ℝ) : Set ℂ :=
  {z | dist z c ∈ Ioc (Real.exp a) (Real.exp b)}

@[expose] def strip (a b : ℝ) : Set (ℝ × ℝ) := Ioc a b ×ˢ Ioc (-π) π

@[expose] def roll (c : ℂ) (p : ℝ × ℝ) : ℂ := c + Complex.exp ⟨p.1, p.2⟩

variable {a b : ℝ} {c : ℂ} {f : ℂ → ℝ}

lemma band_ms : MeasurableSet (band c a b) :=
  measurableSet_Ioc.preimage (by fun_prop)

lemma strip_ms : MeasurableSet (strip a b) :=
  measurableSet_Ioc.prod measurableSet_Ioc

lemma roll_dist (p : ℝ × ℝ) : dist (roll c p) c = Real.exp p.1 := by
  simp [roll, dist_eq_norm, Complex.norm_exp]

lemma roll_smooth : ContDiff ℝ ∞ (roll c) := by
  unfold roll
  change ContDiff ℝ ∞ (fun p => c + Complex.exp (Complex.equivRealProdCLM.symm p))
  fun_prop

lemma roll_sphere {z : ℂ} {s : ℝ} (hz : dist z c = Real.exp s) :
    ∃ t ∈ Ioc (-π) π, roll c (s,t) = z := by
  have hn : z - c ≠ 0 := sub_ne_zero.mpr (dist_pos.mp (hz.symm ▸ Real.exp_pos s))
  have h : (Complex.log (z - c)).re = s := by
    rw [Complex.log_re, ← dist_eq_norm, hz, Real.log_exp]
  refine ⟨(Complex.log (z - c)).im, ?_, ?_⟩
  · rw [Complex.log_im]; exact Complex.arg_mem_Ioc _
  · rw [← h]; simp [roll, Complex.exp_log hn]

local notation "pair" => Complex.measurableEquivRealProd

private lemma bij : BijOn (fun z => c + Complex.exp z) (pair ⁻¹' strip a b) (band c a b) := by
  refine ⟨fun z hz => ?_, fun z hz w hw e =>
    Complex.exp_inj_of_neg_pi_lt_of_le_pi hz.2.1 hz.2.2 hw.2.1 hw.2.2 (add_left_cancel e), ?_⟩
  · change dist (roll c (pair z)) c ∈ Ioc _ _
    rw [roll_dist]
    exact ⟨Real.exp_lt_exp.mpr hz.1.1, Real.exp_le_exp.mpr hz.1.2⟩
  · intro z hz
    have h := (Real.exp_pos a).trans hz.1
    obtain ⟨t, ht, e⟩ := roll_sphere (Real.exp_log h).symm
    exact ⟨⟨Real.log (dist z c),t⟩,
      ⟨⟨(Real.lt_log_iff_exp_lt h).mpr hz.1, (Real.log_le_iff_le_exp h).mpr hz.2⟩, ht⟩, e⟩

@[expose] def rolled (c : ℂ) (f : ℂ → ℝ) (p : ℝ × ℝ) :=
  Real.exp p.1 ^ 2 * f (roll c p)

-- Cf. Paint.lintegral_image_complex
private lemma cov :
    (IntegrableOn f (band c a b) ↔ IntegrableOn (rolled c f) (strip a b)) ∧
    (∫ z in band c a b, f z) = ∫ p in strip a b, rolled c f p := by
  let R z := c + Complex.exp z
  have hd z : HasDerivAt R (Complex.exp z) z := (Complex.hasDerivAt_exp z).const_add _
  have hs := strip_ms (a := a) (b := b)
  have h := bij (a := a) (b := b) (c := c)
  have hh z (_ : z ∈ pair ⁻¹' strip a b) :=
    (((hd z).differentiableAt.restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
      (s := pair ⁻¹' strip a b))
  have he : (fun z => |(fderiv ℝ R z).det| • f (R z)) = rolled c f ∘ pair := by
    ext z
    rw [Arcs.Surface.det_of_hasDeriv (hd z), Complex.norm_exp, abs_of_nonneg (sq_nonneg _)]
    rfl
  have mp := Complex.volume_preserving_equiv_real_prod.restrict_preimage hs
  have hms := hs.preimage (pair).measurable
  rw [← h.image_eq, integral_image_eq_integral_abs_det_fderiv_smul _ hms hh h.injOn,
    integrableOn_image_iff_integrableOn_abs_det_fderiv_smul _ hms hh h.injOn, he]
  refine ⟨?_, mp.integral_comp (pair).measurableEmbedding _⟩
  rw [IntegrableOn, IntegrableOn, ← mp.map_eq, (pair).measurableEmbedding.integrable_map_iff]

lemma band_integrable :
    IntegrableOn f (band c a b) ↔ IntegrableOn (rolled c f) (strip a b) :=
  cov.1

lemma band_integral :
    (∫ z in band c a b, f z) = ∫ p in strip a b, rolled c f p :=
  cov.2

lemma band_ae {P : ℂ → Prop} (h : ∀ᵐ z ∂volume.restrict (band c a b), P z) :
    ∀ᵐ p ∂volume.restrict (strip a b), P (roll c p) := by
  classical
  let f : ℂ → ℝ := fun z => if P z then 0 else 1
  have hf : f =ᵐ[volume.restrict (band c a b)] 0 := h.mono fun z hz => ite_eq_left hz
  have hz : (∫ z in band c a b, f z) = 0 := by rw [MeasureTheory.integral_congr_ae hf]; simp
  rw [band_integral, integral_eq_zero_iff_of_nonneg _
    (band_integrable.mp (integrable_zero _ _ _ |>.congr hf.symm))] at hz
  · filter_upwards [hz] with p hp
    simpa [rolled, f, Real.exp_ne_zero] using hp
  · intro p
    unfold rolled f
    positivity

/-! ## Good slices -/

@[expose] def ink (f : ℂ → ℝ) (z : ℂ) : ℝ := ‖fderiv ℝ f z‖ ^ 2

@[expose] def inkpot (f : ℂ → ℝ) : ℝ := ∫ z, ink f z

lemma inkpot_nonneg (f : ℂ → ℝ) : 0 ≤ inkpot f :=
  MeasureTheory.integral_nonneg fun _ => sq_nonneg _

private lemma osc (hab : a < b) {u g : ℝ → ℝ} (hu : LocallyLipschitz u)
    (hi : IntegrableOn g (Ioc a b))
    (hd : ∀ᵐ t ∂volume.restrict (Ioc a b), deriv u t ^ 2 ≤ g t)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    (u x - u y) ^ 2 ≤ (b-a) * ∫ t in Ioc a b, g t := by
  wlog hxy : y ≤ x generalizing x y
  · rw [sub_sq_comm]
    exact this hy hx (le_of_not_ge hxy)
  obtain ⟨_, hu⟩ := (hu.locallyLipschitzOn (s := uIcc y x)).exists_lipschitzOnWith_of_compact
    isCompact_uIcc
  have ha := hu.absolutelyContinuousOnInterval
  have hft := ha.integral_deriv_eq_sub
  have hj := ha.intervalIntegrable_deriv
  set d := u x - u y
  set l := b - a
  have hl : 0 < l := sub_pos.mpr hab
  have sub := Ioc_subset_Ioc hy.1 hx.2
  have m := setIntegral_mono_set (s := Ioc y x) hi (hd.mono fun t h => (sq_nonneg _).trans h)
    (Eventually.of_forall sub)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left m hl.le)
  have r : (∫ t in Ioc y x, 2*d*l * deriv u t) ≤
      ∫ t in Ioc y x, d^2 + l^2 * g t := by
    refine integral_mono_ae (hj.1.const_mul _)
      ((integrable_const _).add ((hi.mono_set sub).const_mul _)) ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset sub hd] with t ht
    linear_combination l^2 * ht + sq_nonneg (l * deriv u t - d)
  rw [MeasureTheory.integral_const_mul, ← integral_of_le hxy, hft,
    MeasureTheory.integral_add (integrable_const _) ((hi.mono_set sub).const_mul _),
    MeasureTheory.integral_const_mul, setIntegral_const, Real.volume_real_Ioc_of_le hxy,
    smul_eq_mul] at r
  change 2*d*l*d ≤ _ at r
  apply (mul_le_mul_iff_right₀ hl).mp
  have hxy' : x - y ≤ l := sub_le_sub hx.2 hy.1
  linear_combination r + d^2 * hxy'

lemma deriv_roll_s (c : ℂ) (t s : ℝ) :
    HasDerivAt (fun r => roll c (r,t)) (Complex.exp ⟨s,t⟩) s := by
  have h : HasDerivAt (fun s : ℝ => (⟨s,t⟩ : ℂ)) 1 s := by
    simp only [Complex.mk_eq_add_mul_I]
    simpa using ((hasDerivAt_id' s).ofReal_comp.add_const (t*Complex.I))
  simpa [roll] using h.cexp.const_add c

lemma deriv_roll_t (c : ℂ) (s t : ℝ) :
    HasDerivAt (fun u => roll c (s,u)) (Complex.exp ⟨s,t⟩ * Complex.I) t := by
  have h : HasDerivAt (fun t : ℝ => (⟨s,t⟩ : ℂ)) Complex.I t := by
    simp only [Complex.mk_eq_add_mul_I]
    simpa using (((hasDerivAt_id' t).ofReal_comp.mul_const Complex.I).const_add (s : ℂ))
  exact h.cexp.const_add c

private lemma speed_le {p : ℝ × ℝ} {v : ℂ} (hv : ‖v‖ = Real.exp p.1) :
    fderiv ℝ f (roll c p) v ^ 2 ≤ rolled c (ink f) p := by
  unfold rolled ink
  rw [mul_comm, ← hv, ← mul_pow]
  exact sq_le_sq' (neg_le.mp ((neg_le_abs _).trans ((fderiv ℝ f _).le_opNorm v)))
    ((le_abs_self _).trans ((fderiv ℝ f _).le_opNorm v))

lemma strip_measure :
    volume.restrict (strip a b) =
      (volume.restrict (Ioc a b)).prod (volume.restrict (Ioc (-π) π)) := by
  rw [Measure.prod_restrict]
  rfl

private lemma choose_slice (hab : a+1 ≤ b) {g : ℝ → ℝ} {P : ℝ → Prop}
    (hi : IntegrableOn g (Ioc a b)) (hle : ∫ x in Ioc a b, g x ≤ inkpot f)
    (hp : ∀ᵐ x ∂volume.restrict (Ioc a b), P x) :
    ∃ x ∈ Ioo a b, P x ∧ g x ≤ inkpot f := by
  have hw : a < b := by linarith
  have hm : volume.restrict (Ioc a b) ≠ 0 :=
    Measure.restrict_eq_zero.not.mpr (by simp [hw])
  have h : ∀ᵐ x ∂volume.restrict (Ioc a b), x ∈ Ioo a b := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact ae_restrict_mem measurableSet_Ioo
  obtain ⟨x, hx, hx'⟩ := exists_notMem_null_le_average hm hi (ae_iff.mp (h.and hp))
  simp only [mem_ofPred, not_not] at hx
  refine ⟨x, hx.1, hx.2, hx'.trans ?_⟩
  rw [average_eq, smul_eq_mul]
  have e : (volume.restrict (Ioc a b)).real univ = b-a := by
    simp [measureReal_def, sub_nonneg.mpr hw.le]
  rw [e, inv_mul_le_iff₀ (sub_pos.mpr hw)]
  exact hle.trans (le_mul_of_one_le_left (inkpot_nonneg _) (by linarith))

private lemma prep (hl : LocallyLipschitz f) (hi : Integrable (ink f))
    (c : ℂ) (a b : ℝ) :
    Integrable (rolled c (ink f)) (volume.restrict (strip a b)) ∧
    (∫ p in strip a b, rolled c (ink f) p) ≤ inkpot f ∧
    (∀ᵐ p ∂volume.restrict (strip a b), DifferentiableAt ℝ f (roll c p)) := by
  rw [← band_integral]
  refine ⟨band_integrable.mp hi.integrableOn, setIntegral_le_integral hi
    (.of_forall fun _ => sq_nonneg _), band_ae ?_⟩
  exact ((Rough.lip isOpen_univ hl.locallyLipschitzOn).mono (subset_univ _)).diff

lemma loop (hl : LocallyLipschitz f) (hi : Integrable (ink f)) (c : ℂ) (hab : a+1 ≤ b) :
    ∃ s ∈ Ioo a b, ∀ x y, dist x c = Real.exp s → dist y c = Real.exp s →
      (f x - f y)^2 ≤ (π - -π) * inkpot f := by
  have h := prep hl hi c a b
  rw [strip_measure] at h
  obtain ⟨i, e, d⟩ := h
  rw [integral_prod _ i] at e
  obtain ⟨s, hs, ⟨j, d⟩, v⟩ := choose_slice hab i.integral_prod_left e
    (i.prod_right_ae.and (Measure.ae_ae_of_ae_prod d))
  refine ⟨s, hs, fun x y hx hy => ?_⟩
  obtain ⟨t, ht, rfl⟩ := roll_sphere hx
  obtain ⟨u, hu, rfl⟩ := roll_sphere hy
  have hp : -π < π := by linarith [Real.pi_pos]
  let p t := roll c (s,t)
  have hc : ContDiff ℝ 1 p := (roll_smooth.of_le (by simp)).comp (by fun_prop)
  refine (osc hp (hl.comp hc.locallyLipschitz) j ?_
    (Ioc_subset_Icc_self ht) (Ioc_subset_Icc_self hu)).trans
    (mul_le_mul_of_nonneg_left v (sub_nonneg.mpr hp.le))
  filter_upwards [d] with w hw
  rw [(HasFDerivAt.comp_hasDerivAt (f := p) _ hw.hasFDerivAt (deriv_roll_t c s w)).deriv]
  exact speed_le (by simp [Complex.norm_exp])

lemma ae_snd_fst {μ ν : Measure ℝ} [SFinite μ] [SFinite ν] {p : ℝ × ℝ → Prop}
    (h : ∀ᵐ v ∂μ.prod ν, p v) : ∀ᵐ t ∂ν, ∀ᵐ s ∂μ, p (s,t) :=
  Measure.ae_ae_of_ae_prod ((show MeasurePreserving Prod.swap (ν.prod μ) (μ.prod ν) from
    ⟨measurable_swap, Measure.prod_swap⟩).quasiMeasurePreserving.ae h)

lemma spoke (hl : LocallyLipschitz f) (hi : Integrable (ink f)) (c : ℂ) (hab : a < b) :
    ∃ t, ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      (f (roll c (x,t)) - f (roll c (y,t))) ^ 2 ≤ (b - a) * inkpot f := by
  have h := prep hl hi c a b
  rw [strip_measure] at h
  obtain ⟨i, e, d⟩ := h
  rw [integral_prod_symm _ i] at e
  obtain ⟨t, _, ⟨j, d⟩, v⟩ := choose_slice (by linarith [Real.two_le_pi])
    i.integral_prod_right e (i.prod_left_ae.and (ae_snd_fst d))
  let p s := roll c (s,t)
  have hc : ContDiff ℝ 1 p := (roll_smooth.of_le (by simp)).comp (by fun_prop)
  refine ⟨t, fun x hx y hy => (osc hab (hl.comp hc.locallyLipschitz) j ?_ hx hy).trans
    (mul_le_mul_of_nonneg_left v (sub_nonneg.mpr hab.le))⟩
  filter_upwards [d] with w hw
  rw [(HasFDerivAt.comp_hasDerivAt (f := p) _ hw.hasFDerivAt (deriv_roll_s c t w)).deriv]
  exact speed_le (by simp [Complex.norm_exp])

private lemma bridge (hl : LocallyLipschitz f) (hi : Integrable (ink f))
    {x c : ℂ} {a b s : ℝ} (hab : a ≤ b) (hc : dist c x ≤ Real.exp b) (hs : s ∈ Ioo (b+1) (b+2)) :
    ∃ z, dist z x = Real.exp s ∧
      ∃ r ∈ Ioo 0 (Real.exp a), ∀ y ∈ sphere c r,
        |f y - f z| ≤ 2 * √(8 * (1 + (b-a)) * inkpot f) := by
  obtain ⟨l, hl', low⟩ := loop (a := a-1) (b := a) hl hi c (by linarith)
  have hlb : l ≤ b := hl'.2.le.trans hab
  have hla : l < b+3 := by linarith
  obtain ⟨t, mid⟩ := spoke hl hi c hla
  let p u := roll c (u,t)
  have hp : Continuous p := roll_smooth.continuous.comp (by fun_prop)
  have double (r : ℝ) : 2 * Real.exp r ≤ Real.exp (r+1) := by
    rw [Real.exp_add, mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp 1]) (Real.exp_pos r).le
  have small : dist (p l) x ≤ Real.exp s :=
    (dist_triangle _ c _).trans <| calc
      _ ≤ Real.exp b + Real.exp b := add_le_add ((roll_dist _).trans_le
        (Real.exp_le_exp.mpr hlb)) hc
      _ ≤ _ := by rw [← two_mul]; exact (double _).trans (Real.exp_le_exp.mpr hs.1.le)
  have big : Real.exp s ≤ dist (p (b+3)) x := by
    have h := dist_triangle_right (p (b+3)) c x
    rw [show dist (p (b+3)) c = _ from roll_dist _] at h
    have h₁ := (double s).trans (Real.exp_le_exp.mpr (show s+1 ≤ b+3 by linarith [hs.2]))
    have h₂ := hc.trans (Real.exp_le_exp.mpr (show b ≤ s by linarith [hs.1]))
    linarith
  obtain ⟨u, hu, e⟩ := intermediate_value_Icc hla.le
    (hp.dist (continuous_const (y := x))).continuousOn ⟨small, big⟩
  refine ⟨p u, e, Real.exp l, ⟨Real.exp_pos _, Real.exp_lt_exp.mpr hl'.2⟩, fun y hy => ?_⟩
  rw [two_mul]
  refine (abs_sub_le _ (f (p l)) _).trans (add_le_add
    (Real.le_sqrt_of_sq_le ?_) (Real.le_sqrt_of_sq_le ?_))
  · rw [sq_abs]
    exact (low _ _ hy (roll_dist _)).trans
      (mul_le_mul_of_nonneg_right (by linarith [Real.pi_le_four]) (inkpot_nonneg _))
  · rw [sq_abs]
    exact (mid _ (left_mem_Icc.mpr hla.le) u hu).trans
      (mul_le_mul_of_nonneg_right (by linarith [hl'.1]) (inkpot_nonneg _))

theorem CapacityEstimate.of_prerequisites : CapacityEstimate := by
  constructor
  refine ⟨200, by norm_num, ?_⟩
  intro f hl hi r R hr hrR x y hxy A B hAB hA hB
  change _ ≤ _ * inkpot f
  let a := Real.log r
  let b := Real.log R
  have ha : Real.exp a = r := Real.exp_log hr
  have hb : Real.exp b = R := Real.exp_log (hr.trans_le hrR)
  have hab : a ≤ b := Real.log_le_log hr hrR
  obtain ⟨s, hs, h⟩ := loop (a := b+1) (b := b+2) hl hi x (by linarith)
  obtain ⟨z, hz, t, ht, h₁⟩ := bridge hl hi (x := x) (c := x) hab (by rw [dist_self]; positivity) hs
  obtain ⟨w, hw, u, hu, h₂⟩ := bridge hl hi (x := x) (c := y) hab (by rwa [dist_comm, hb]) hs
  rw [ha] at ht hu
  obtain ⟨z', hz', hA'⟩ := hA t ht
  obtain ⟨w', hw', hB'⟩ := hB u hu
  have h₃ : f w - f z ≤ √(8 * (1 + (b-a)) * inkpot f) :=
    Real.le_sqrt_of_sq_le ((h w z hw hz).trans (mul_le_mul_of_nonneg_right
      (by linarith [Real.pi_le_four]) (inkpot_nonneg _)))
  have he : B - A ≤ 5 * √(8 * (1 + (b-a)) * inkpot f) := by
    linarith only [hA', hB', h₃, (abs_le.mp (h₁ z' hz')).1, (abs_le.mp (h₂ w' hw')).2]
  refine (pow_le_pow_left₀ (sub_nonneg.mpr hAB) he 2).trans ?_
  have hp : 0 ≤ 8 * (1 + (b-a)) * inkpot f :=
    mul_nonneg (by linarith) (inkpot_nonneg _)
  rw [mul_pow, Real.sq_sqrt hp, Real.log_div (hr.trans_le hrR).ne' hr.ne']
  exact le_of_eq (by unfold a b; ring)

/-! ## Log cutoff -/

lemma D_log_dist {z : ℂ} (h : z ≠ c) :
    HasFDerivAt (fun w => Real.log (dist w c))
      (((dist z c)^2)⁻¹ • innerSL ℝ (z - c)) z := by
  simp_rw [dist_eq_norm]
  have hp := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  have hd := ((((hasFDerivAt_id (𝕜 := ℝ) z).sub_const c).norm_sq).log
    (pow_ne_zero _ hp)).const_mul (1/2 : ℝ)
  convert! hd using 1
  · ext; rw [Real.log_pow]; norm_num; ring
  · apply ContinuousLinearMap.ext; intro v; simp; ring

variable {q : ℝ → ℝ}

structure Ramp (q : ℝ → ℝ) (a b : ℝ) : Prop where
  lt : a < b
  values t : q t ∈ Icc 0 1
  low {t} : t ≤ a → q t = 1
  high {t} : b ≤ t → q t = 0

open scoped Classical in
@[expose] def radial (q : ℝ → ℝ) (c z : ℂ) : ℝ :=
  if z = c then 1 else q (Real.log (dist z c))

structure Radiates (f : ℂ → ℝ) (c : ℂ) (a b : ℝ) : Prop where
  values z : f z ∈ Icc 0 1
  low {z} : dist z c ≤ Real.exp a → f z = 1
  high {z} : Real.exp b ≤ dist z c → f z = 0

lemma radiates (h : Ramp q a b) : Radiates (radial q c) c a b := by
  unfold radial
  constructor
  · intro z; split
    · simp
    · exact h.values _
  · intro z hz; split
    · rfl
    · rename_i hn
      exact h.low ((Real.log_le_iff_le_exp (dist_pos.mpr hn)).mpr hz)
  · intro z hz
    have hp := (Real.exp_pos b).trans_le hz
    rw [ite_eq_right (dist_pos.mp hp)]
    exact h.high ((Real.le_log_iff_exp_le hp).mpr hz)

lemma Radiates.support (h : Radiates f c a b) : tsupport f ⊆ closedBall c (Real.exp b) :=
  closure_minimal (fun _ hz => le_of_not_gt fun e => hz (h.high e.le)) isClosed_closedBall

lemma Radiates.compact (h : Radiates f c a b) : HasCompactSupport f :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) h.support

lemma Radiates.inner (h : Radiates f c a b) {z : ℂ} (hz : dist z c < Real.exp a) :
    f =ᶠ[𝓝 z] 1 := by
  filter_upwards [isOpen_ball.mem_nhds (mem_ball.mpr hz)] with w hw
  exact h.low (mem_ball.mp hw).le

lemma Radiates.ae_D_zero (h : Radiates f c a b) :
    ∀ᵐ z ∂volume, z ∉ band c a b → fderiv ℝ f z = 0 := by
  have hn : volume (sphere c (Real.exp a)) = 0 := Measure.addHaar_sphere _ _ _
  filter_upwards [show ∀ᵐ z ∂volume, z ∉ sphere c (Real.exp a) from compl_mem_ae_iff.mpr hn]
    with z hz hz'
  rcases lt_or_gt_of_ne (mt mem_sphere.mpr hz) with e|e
  · rw [(h.inner e).fderiv_eq]; simp
  · have ht : z ∉ tsupport f := fun ht => hz' ⟨e, h.support ht⟩
    rw [(notMem_tsupport_iff_eventuallyEq.mp ht).fderiv_eq]; simp

lemma radial_germ {z : ℂ} (hn : z ≠ c) :
    radial q c =ᶠ[𝓝 z] (q ∘ fun w => Real.log (dist w c)) := by
  filter_upwards [eventually_ne_nhds hn] with w hw using ite_eq_right hw

lemma log_dist_smooth {z : ℂ} (hn : z ≠ c) :
    ContDiffAt ℝ ∞ (fun w => Real.log (dist w c)) z :=
  (contDiffAt_id.dist ℝ contDiffAt_const hn).log (dist_pos.mpr hn).ne'

lemma radial_smooth (h : Ramp q a b) (hq : ContDiff ℝ ∞ q) :
    ContDiff ℝ ∞ (radial q c) := by
  refine contDiff_iff_contDiffAt.mpr fun z => ?_
  by_cases hn : z = c
  · subst z
    exact contDiffAt_const.congr_of_eventuallyEq
      ((radiates h).inner (by rw [dist_self]; positivity))
  exact (hq.contDiffAt.comp z (log_dist_smooth hn)).congr_of_eventuallyEq (radial_germ hn)

lemma D_radial {z : ℂ} (hn : z ≠ c) {d : ℝ}
    (hd : HasDerivAt q d (Real.log (dist z c))) :
    fderiv ℝ (radial q c) z = d • (((dist z c)^2)⁻¹ • innerSL ℝ (z - c)) := by
  rw [(radial_germ hn).fderiv_eq, (hd.hasFDerivAt.comp z (D_log_dist hn)).fderiv]
  apply ContinuousLinearMap.ext
  intro v
  change _ * d = d * _
  exact mul_comm _ _

private lemma radial_rolled (hq : ContDiff ℝ ∞ q) (p : ℝ × ℝ) :
    rolled c (ink (radial q c)) p = deriv q p.1 ^ 2 := by
  have hp : roll c p ≠ c := dist_pos.mp (by rw [roll_dist]; positivity)
  unfold rolled ink
  rw [D_radial hp ((hq.differentiable (by simp) _).hasDerivAt), norm_smul, norm_smul,
    innerSL_apply_norm, ← dist_eq_norm, roll_dist, Real.log_exp, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos (by positivity : 0 < ((Real.exp p.1)^2)⁻¹),
    mul_pow, sq_abs]
  field_simp

private lemma radial_bound (h : Ramp q a b) (hq : ContDiff ℝ ∞ q) (D : ℝ)
    (hD : ∀ s ∈ Ioc a b, deriv q s ^ 2 ≤ D / (b-a)^2) :
    inkpot (radial q c) ≤ ((π - -π) * D) / (b-a) := by
  have hz : ∀ᵐ z ∂volume, z ∉ band c a b → ink (radial q c) z = 0 :=
    (radiates (c := c) h).ae_D_zero.mono fun z he hz => by simp [ink, he hz]
  unfold inkpot
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero hz, band_integral, strip_measure]
  simp_rw [radial_rolled hq]
  let μ := (volume.restrict (Ioc a b)).prod (volume.restrict (Ioc (-π) π))
  have : 0 < b - a := sub_pos.mpr h.lt
  calc
    _ ≤ ∫ _p : ℝ × ℝ, D / (b-a)^2 ∂μ := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) (integrable_const _)
      rw [← strip_measure]
      exact (ae_restrict_mem strip_ms).mono fun p hp => hD _ hp.1
    _ = _ := by
      rw [MeasureTheory.integral_const, smul_eq_mul]
      rw [measureReal_def, ← univ_prod_univ]
      dsimp only [μ]
      rw [Measure.prod_prod, ENNReal.toReal_mul, Measure.restrict_apply_univ,
        Measure.restrict_apply_univ, Real.volume_Ioc, Real.volume_Ioc,
        ENNReal.toReal_ofReal this.le, ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
      field_simp

open Real (smoothTransition) in
lemma cutoff_log :
    ∃ C > (0 : ℝ), ∀ {a b : ℝ}, a < b → ∀ c,
      ∃ f, ContDiff ℝ ∞ f ∧ Radiates f c a b ∧ inkpot f ≤ C / (b-a) := by
  have hs : ContDiff ℝ ∞ smoothTransition := Real.smoothTransition.contDiff
  obtain ⟨D, hD⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).image
    ((hs.continuous_deriv (by simp)).pow 2)).bddAbove
  have hp : 0 < π - -π := by linarith [Real.pi_pos]
  refine ⟨(π - -π) * (|D| + 1), by positivity, fun {a b} h c => ?_⟩
  let q s := smoothTransition ((b-s)/(b-a))
  have hq : ContDiff ℝ ∞ q := hs.comp (by fun_prop)
  have hp : 0 < b-a := sub_pos.mpr h
  have hr : Ramp q a b :=
    ⟨h, fun t => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
      fun ht => Real.smoothTransition.one_of_one_le
        ((one_le_div hp).mpr (by linarith)),
      fun ht => Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hp.le)⟩
  refine ⟨radial q c, radial_smooth hr hq, radiates hr, radial_bound hr hq _ fun s ht => ?_⟩
  have hg : HasDerivAt q (deriv smoothTransition ((b-s)/(b-a)) * (-1/(b-a))) s :=
    (hs.differentiable (by simp) _).hasDerivAt.comp s
      (((hasDerivAt_id' s).const_sub b).div_const _)
  rw [hg.deriv, ← mul_div_assoc, div_pow, mul_neg_one, even_two.neg_pow]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  refine le_trans (b := D) ?_ (by linarith [le_abs_self D])
  apply hD
  exact ⟨_, ⟨div_nonneg (sub_nonneg.mpr ht.2) hp.le,
    (div_le_one hp).mpr (by linarith [ht.1])⟩, rfl⟩

/-! ## Ratio bounds from resistance -/

/-- For a good diffeomorphism we only need one inequality on energy. -/
@[expose] def Shrinks (K : ℝ) (φ : ℂ ≃ₜ ℂ) : Prop :=
  ∀ ⦃f : ℂ → ℝ⦄, ContDiff ℝ ∞ f → HasCompactSupport f →
    LocallyLipschitz (f ∘ φ) ∧ Integrable (ink (f ∘ φ)) ∧
    inkpot (f ∘ φ) ≤ K * inkpot f

private lemma far (φ : ℂ ≃ₜ ℂ) {x y : ℂ} (hy : x ≠ y) {r : ℝ} (hr : 0 < r) :
    ∃ w ∈ sphere y r, dist (φ y) (φ x) ≤ dist (φ w) (φ x) := by
  have hmem := mem_closedBall_self (x := y) hr.le
  obtain ⟨w, hw, h⟩ := (isCompact_closedBall y r).exists_isMaxOn ⟨y, hmem⟩
    (φ.continuous.dist (continuous_const (y := φ x))).continuousOn
  refine ⟨w, mem_sphere.mpr ((mem_closedBall.mp hw).eq_or_lt.resolve_right fun he => ?_), h hmem⟩
  have hp := (dist_pos.mpr (φ.injective.ne hy.symm)).trans_le (h hmem)
  have hv : φ w ∈ interior (closedBall (φ x) (dist (φ w) (φ x))) :=
    interior_maximal
      (by rintro _ ⟨z, hz, rfl⟩; exact h (ball_subset_closedBall hz))
      (φ.isOpenMap _ isOpen_ball) ⟨w, he, rfl⟩
  rw [interior_closedBall _ hp.ne'] at hv
  exact (lt_irrefl _ (mem_ball.mp hv))

@[expose] def pitch (x y z : ℂ) : ℝ := Real.log (dist x y) - Real.log (dist x z)

private lemma pitch_le (K : ℝ) (hK : 0 ≤ K) :
    ∃ L > (1 : ℝ), ∀ φ, Shrinks K φ → ∀ x y z, x ≠ y → x ≠ z →
      pitch (φ x) (φ y) (φ z) ≤ L * (1 + max (pitch x y z) 0) := by
  have : CapacityEstimate := CapacityEstimate.of_prerequisites
  obtain ⟨D, hD, res⟩ := CapacityEstimate.bound
  obtain ⟨C, hC, cut⟩ := cutoff_log
  refine ⟨D * K * C + 2, by linarith [show 0 ≤ D * K * C by positivity],
    fun φ hφ x y z hy hz => ?_⟩
  let a := Real.log (dist (φ x) (φ z))
  let b := Real.log (dist (φ x) (φ y))
  change b - a ≤ _
  have hp : 0 < 1 + max (pitch x y z) 0 := add_pos_of_pos_of_nonneg one_pos (le_max_right _ _)
  by_cases hab : a < b
  swap
  · exact (sub_nonpos.mpr (not_lt.mp hab)).trans (by positivity)
  obtain ⟨f, hf, rad, bound⟩ := cut hab (φ x)
  obtain ⟨hl, hi, hle⟩ := hφ hf rad.compact
  have ha : Real.exp a = dist (φ x) (φ z) := Real.exp_log (dist_pos.mpr (φ.injective.ne hz))
  have hb : Real.exp b = dist (φ x) (φ y) := Real.exp_log (dist_pos.mpr (φ.injective.ne hy))
  have h₁ (t : ℝ) (ht : t ∈ Ioo 0 (dist x z)) : ∃ w ∈ sphere y t, f (φ w) ≤ 0 := by
    obtain ⟨w, hw, he⟩ := far φ hy ht.1
    exact ⟨w, hw, (rad.high (by rwa [hb, dist_comm (φ x)])).le⟩
  have h₂ (t : ℝ) (ht : t ∈ Ioo 0 (dist x z)) : ∃ w ∈ sphere x t, 1 ≤ f (φ w) := by
    have hi : t ∈ Icc (dist (φ.symm (φ x)) x) (dist (φ.symm (φ z)) x) := by
      simpa [dist_comm z] using Ioo_subset_Icc_self ht
    obtain ⟨v, hv, e⟩ := (convex_closedBall (φ x) (Real.exp a)).isPreconnected.intermediate_value
      (mem_closedBall_self (Real.exp_pos a).le)
      (by rw [mem_closedBall, ha, dist_comm])
      (φ.symm.continuous.dist (continuous_const (y := x))).continuousOn hi
    exact ⟨φ.symm v, e, by rw [φ.apply_symm_apply, rad.low hv]⟩
  let k := max (pitch x y z) 0
  have dp := dist_pos.mpr hz
  have hR : dist y x ≤ dist x z * Real.exp k := by
    rw [dist_comm, ← div_le_iff₀' dp,
      ← Real.log_le_iff_le_exp (div_pos (dist_pos.mpr hy) dp),
      Real.log_div (dist_pos.mpr hy).ne' dp.ne']
    exact le_max_left _ _
  have h := res hl hi dp
    (le_mul_of_one_le_right dp.le (Real.one_le_exp (le_max_right _ _))) hR zero_le_one h₁ h₂
  rw [mul_div_cancel_left₀ _ dp.ne', Real.log_exp, sub_zero, one_pow] at h
  change 1 ≤ D * (1 + k) * inkpot (f ∘ φ) at h
  have h' := h.trans (mul_le_mul_of_nonneg_left
    (hle.trans (mul_le_mul_of_nonneg_left bound hK)) (mul_nonneg hD.le hp.le))
  rw [← mul_div_assoc, ← mul_div_assoc, le_div_iff₀ (sub_pos.mpr hab)] at h'
  change b-a ≤ _ * (1+k)
  change 0 < 1 + k at hp
  linarith only [h', hp]

private lemma combine {L x y : ℝ} (h : 1 < L) (h₁ : y ≤ L * (1 + max x 0))
    (h₂ : -x ≤ L * (1 + max (-y) 0)) :
    y ≤ (L + 1) + max (x*L⁻¹) (x*L) := by
  have hp := zero_lt_one.trans h
  rcases le_total 0 x with hx|hx
  · rw [max_eq_left hx] at h₁
    linarith [le_max_right (x*L⁻¹) (x*L)]
  rw [max_eq_right hx, add_zero, mul_one] at h₁
  refine le_trans ?_ (add_le_add_right (le_max_left _ _) _)
  rw [← sub_le_iff_le_add', ← div_eq_mul_inv, le_div_iff₀ hp]
  rcases le_total (-y) 0 with hy|hy
  · rw [max_eq_right hy] at h₂
    linarith [mul_le_mul_of_nonneg_right h₁ hp.le]
  · rw [max_eq_left hy] at h₂
    linarith [sq_nonneg L]

lemma qs_ink (K : ℝ) (hK : 0 ≤ K) :
    ∃ C > 1, ∃ α ∈ Ioo (0 : ℝ) 1,
      ∀ φ, Shrinks K φ → Shrinks K φ.symm → Quasisym C α φ := by
  obtain ⟨L, h, hh⟩ := pitch_le K hK
  have hp := zero_lt_one.trans h
  refine ⟨Real.exp (L+1), Real.one_lt_exp_iff.mpr (by linarith),
    L⁻¹, ⟨by positivity, inv_lt_one_of_one_lt₀ h⟩,
    fun φ h₁ h₂ x y z hz => ?_⟩
  rw [inv_inv]
  by_cases hy : x = y
  · subst y
    rw [dist_self, zero_div]; positivity
  have a := φ.injective.ne hy
  have b := φ.injective.ne hz
  have hb := hh _ h₂ _ _ _ b a
  rw [Real.rpow_def_of_pos (div_pos (dist_pos.mpr hy) (dist_pos.mpr hz)),
    Real.rpow_def_of_pos (div_pos (dist_pos.mpr hy) (dist_pos.mpr hz)),
    Real.log_div (dist_pos.mpr hy).ne' (dist_pos.mpr hz).ne',
    ← Real.exp_monotone.map_max, ← Real.exp_add,
    ← Real.log_le_iff_le_exp (div_pos (dist_pos.mpr a) (dist_pos.mpr b)),
    Real.log_div (dist_pos.mpr a).ne' (dist_pos.mpr b).ne']
  apply combine h (hh _ h₁ _ _ _ hy hz)
  simpa [pitch] using hb

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus
