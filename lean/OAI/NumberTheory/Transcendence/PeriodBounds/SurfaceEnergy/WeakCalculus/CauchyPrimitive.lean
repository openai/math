module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus.LogAnnuli
public import OAI.NumberTheory.Transcendence.Arcs.Surface.HodgeEnergy
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.Wirtinger
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import all OAI.NumberTheory.Transcendence.Geo.Analytic.WirtingerPrimitive

/-!
# Cauchy primitive and energy

Infrastructure for smooth Beltrami.

* `dq p`: derivative followed by p; includes `Plane.plus` and
  `Plane.minus` (Wirtinger derivatives).
* `BallFn`: smooth function supported in a given disk.
* Global bounded solution of the d-bar equation for `BallFn`, via
  `Geo.Analytic.WirtingerPrimitive`. Bounds also patterned on
  `SurfaceEnergy.MeromorphicJets.CurrentPlane`. Private import-all as there, using
  moments and smoothness lemmas, also adapting parts to other
  derivatives.
* For bounded smooth u with d-bar supported in a disk, ∂ energy
  bounded by d-bar energy (on that disk).
* Sobolev sup norm control and application to convergence of
  the iteration: `Tame.recurrence`. Differentiating a recurrence
  with error gives another such.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus

open Set Filter MeasureTheory Topology

open Arcs.Surface
open Metric
open scoped ContDiff Real

abbrev ProbeD := Op →L[ℂ] ℂ

@[expose] def dq (p : ProbeD) (f : ℂ → ℂ) (z : ℂ) := p (fderiv ℝ f z)

variable (p : ProbeD) {f g : ℂ → ℂ} {r : ℝ} {z : ℂ}

lemma smooth_dq (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (dq p f) :=
  (p.restrictScalars ℝ).contDiff.comp (hf.fderiv_right (by simp))

lemma dq_add (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    dq p (f + g) = dq p f + dq p g := by
  ext1
  rw [dq, fderiv_add (hf.differentiable (by simp) _) (hg.differentiable (by simp) _), map_add]
  rfl

lemma dq_sub (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    dq p (f - g) = dq p f - dq p g := by
  ext1
  rw [dq, fderiv_sub (hf.differentiable (by simp) _) (hg.differentiable (by simp) _), map_sub]
  rfl

lemma dq_mul (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    dq p (f * g) = f * dq p g + dq p f * g := by
  rw [mul_comm (dq p f) g]
  ext1
  rw [dq, fderiv_mul (hf.differentiable (by simp) _) (hg.differentiable (by simp) _),
    map_add, map_smul, map_smul]
  rfl

lemma dq_fderiv (hf : ContDiff ℝ ∞ f) :
    fderiv ℝ (dq p f) z = (p.restrictScalars ℝ).comp (fderiv ℝ (fderiv ℝ f) z) :=
  ((p.restrictScalars ℝ).hasFDerivAt.comp z
    ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z).hasFDerivAt).fderiv

@[expose] def probeD (a : ℂ) : ProbeD where
  toFun L := L a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (ContinuousLinearMap.apply ℝ ℂ a).continuous

open Complex (I)

lemma dq_comm_plus (hf : ContDiff ℝ ∞ f) :
    dq p (dq Plane.plus f) = dq Plane.plus (dq p f) := by
  ext1 z
  let B := fderiv ℝ (fderiv ℝ f) z
  have h : (Plane.plus.restrictScalars ℝ).comp B =
      (2:ℂ)⁻¹ • (B 1 - I • B I) := by
    ext1 a
    change Plane.plus (B a) = 2⁻¹ * (B 1 a - I * B I a)
    have s (v) : B a v = B v a :=
      (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq a v
    rw [Plane.plus_eq, s 1, s I, div_eq_inv_mul]
  conv_lhs => rw [dq, dq_fderiv _ hf, h, map_smul, map_sub, map_smul]
  conv_rhs => rw [dq, dq_fderiv _ hf, Plane.plus_eq, div_eq_inv_mul]
  rfl

private lemma dq_minus (f : ℂ → ℂ) (z : ℂ) :
    dq Plane.minus f z = Analytic.Wirtinger.dm 1 f z := by
  rw [dq, Plane.minus_eq, Analytic.Wirtinger.dm, Analytic.Wirtinger.minus_apply]
  simp only [smul_eq_mul, mul_one, div_eq_inv_mul]

lemma dq_holo (hf : DifferentiableAt ℝ f z) (h : dq Plane.minus f z = 0) :
    DifferentiableAt ℂ f z :=
  MeromorphicJets.differentiable_of_dm_zero hf (dq_minus f z ▸ h)

lemma dq_support : tsupport (dq p f) ⊆ tsupport f :=
  closure_minimal (fun z hz => tsupport_fderiv_subset ℝ <|
    subset_tsupport _ (fun e => hz <| by rw [dq, e, map_zero])) (isClosed_tsupport _)

structure BallFn (r : ℝ) (f : ℂ → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ f
  support : tsupport f ⊆ closedBall 0 r

lemma BallFn.der (hf : BallFn r f) : BallFn r (dq p f) :=
  ⟨smooth_dq p hf.1, (dq_support p).trans hf.2⟩

lemma BallFn.compact (hf : BallFn r f) : HasCompactSupport f :=
  (isCompact_closedBall ..).of_isClosed_subset (isClosed_tsupport _) hf.support

lemma BallFn.out (hf : BallFn r f) (hz : r < ‖z‖) : f z = 0 :=
  image_eq_zero_of_notMem_tsupport (fun h =>
    hz.not_ge (mem_closedBall_zero_iff.mp (hf.support h)))

lemma BallFn.mul (hf : BallFn r f) (hg : ContDiff ℝ ∞ g) :
    BallFn r (f * g) :=
  ⟨hf.1.mul hg, tsupport_mul_subset_left.trans hf.2⟩

lemma BallFn.add (hf : BallFn r f) (hg : BallFn r g) :
    BallFn r (f + g) :=
  ⟨hf.1.add hg.1, (tsupport_add _ _).trans (union_subset hf.2 hg.2)⟩

section Primitive

open Analytic.Wirtinger intervalIntegral

def dip (r : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  primitive 1 (‖z‖ + 2 * r) f z

private lemma dq_integral {a b : ℝ} {u : ℝ → ℂ → ℂ}
    (h : ∀ t ∈ uIcc a b, ContDiffAt ℝ ∞ (Function.uncurry u) (t, z)) :
    dq p (fun y => ∫ t in a..b, u t y) z = ∫ t in a..b, dq p (u t) z := by
  rw [dq, (Analytic.hasFDerivAt_intervalIntegral
    (fun t ht => (h t ht).of_le (by simp))).fderiv]
  exact (p.intervalIntegral_comp_comm (integral_deriv_int h)).symm

private lemma dq_smul (hf : DifferentiableAt ℝ f z) (c : ℂ) :
    dq p (fun y => c • f y) z = c • dq p f z := by
  rw [dq, fderiv_fun_const_smul hf, map_smul]
  rfl

private lemma dq_prim (hf : ContDiff ℝ ∞ f) (a : ℝ) :
    dq p (primitive 1 a f) z = primitive 1 a (dq p f) z := by
  have h (w : ℂ) : ContDiffAt ℝ ∞ f (z + w • 1) := hf.contDiffAt
  unfold primitive
  rw [dq_smul, dq_integral p (fun t _ => smooth_moment h t)]
  · congr 1; apply integral_congr; intro t _
    unfold moment
    dsimp only
    rw [dq_integral p (fun u _ => smooth_moment_integrand h u t)]
    apply integral_congr
    intro u _
    simp only [shift]
    rw [dq_smul, dq, fderiv_comp_add_right]; rfl
    exact (hf.differentiable (by simp) _).comp _ (differentiableAt_id.add_const _)
  exact (Analytic.contDiffAt_intervalIntegral fun t _ => smooth_moment h t).differentiableAt
    (by simp)

variable (hr : 0 < r)
include hr

omit hr in
private lemma moment_vanish (hf : BallFn r f) {a : ℝ} (ha : 0 ≤ a)
    (h : a < ‖z‖ - r ∨ ‖z‖ + r < a) :
    moment 1 f a z = 0 := by
  have van (t) : f (shift 1 t a z) = 0 := by
    apply hf.out
    let u := a • (e t • (1:ℂ))
    change r < ‖z + u‖
    have hu : ‖u‖ = a := by simp [u, e, abs_of_nonneg ha]
    have h1 := norm_sub_le (z + u) u
    have h2 := norm_sub_le (z + u) z
    rw [add_sub_cancel_right] at h1
    rw [add_sub_cancel_left] at h2
    rcases h with h|h <;> linarith
  simp [moment, van]

private lemma dip_germ (hf : BallFn r f) :
    dip r f =ᶠ[𝓝 z] primitive 1 (‖z‖ + 2 * r) f := by
  filter_upwards [continuous_norm.continuousAt.eventually
    (gt_mem_nhds (show ‖z‖ < ‖z‖ + r by linarith))] with y hy
  change ‖y‖ < ‖z‖ + r at hy
  have hi (b) : IntervalIntegrable (fun t => moment 1 f t y) volume 0 b :=
    integrable_moment (fun _ => hf.smooth.contDiffAt) _
  unfold dip primitive
  congr 1
  rw [← sub_eq_zero, integral_interval_sub_left (hi _) (hi _),
    integral_congr (g := fun _ => 0), intervalIntegral.integral_zero]
  intro a ha
  have h : ‖y‖ + r < a :=
    lt_of_lt_of_le (lt_min (by linarith) (by linarith)) ha.1
  exact moment_vanish hf ((by positivity : 0 ≤ ‖y‖ + r).trans h.le) (.inr h)

lemma dip_smooth (hf : BallFn r f) : ContDiff ℝ ∞ (dip r f) :=
  contDiff_iff_contDiffAt.mpr fun _ =>
    (contDiffAt_primitive (fun _ => hf.smooth.contDiffAt) _).congr_of_eventuallyEq
      (dip_germ hr hf)

lemma dq_dip (hf : BallFn r f) : dq p (dip r f) = dip r (dq p f) := by
  ext1 z
  rw [dq, (dip_germ hr hf).fderiv_eq, ← dq, dq_prim _ hf.smooth]
  rfl

lemma minus_dip (hf : BallFn r f) : dq Plane.minus (dip r f) = f := by
  ext1 z
  rw [dq_minus, dm_of_eq (dip_germ hr hf)]
  refine dm_primitive (fun _ => hf.smooth.contDiffAt) (by positivity)
    (fun w hw => hf.out ?_)
  rw [smul_eq_mul, mul_one]
  have := norm_sub_le (z+w) z
  rw [add_sub_cancel_left] at this
  linarith

lemma norm_dip (hf : BallFn r f) {B : ℝ} (hb : ∀ z, ‖f z‖ ≤ B) (z : ℂ) :
    ‖dip r f z‖ ≤ 8 * r * B := by
  -- MeromorphicJets.norm_primitive computation on, here, shorter interval
  let a := max 0 (‖z‖ - 2*r)
  have hv : ∫ t in (0:ℝ)..a, moment 1 f t z = 0 := by
    rcases le_total (‖z‖ - 2*r) 0 with h|h
    · simp [a, max_eq_left h]
    · rw [show a = _ from max_eq_right h,
        integral_congr (g := fun _ => 0), intervalIntegral.integral_zero]
      rw [uIcc_of_le h]
      exact fun _ ht => moment_vanish hf ht.1 (.inl (by linarith [ht.2]))
  have hi (b) : IntervalIntegrable (fun t => moment 1 f t z) volume 0 b :=
    integrable_moment (fun _ => hf.smooth.contDiffAt) _
  have hm (t : ℝ) : ‖moment 1 f t z‖ ≤ (2 * B) * |2 * π - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const (fun s _ => ?_)
    have hw : ‖w s‖ = 2 := by simp [w, e]
    rw [norm_smul, hw]; gcongr; apply hb
  have hd : |‖z‖ + 2 * r - a| ≤ 4 * r := by
    unfold a; cases max_choice (0:ℝ) (‖z‖ - 2*r) <;>
      rw [abs_le] <;> constructor <;> linarith [norm_nonneg z, le_max_right 0 (‖z‖ - 2*r)]
  have hb' := (norm_nonneg _).trans (hb z)
  rw [dip, primitive, ← sub_zero (∫ _ in _.._, _), ← hv,
    integral_interval_sub_left (hi _) (hi _), norm_smul]
  refine (mul_le_mul_of_nonneg_left
    (intervalIntegral.norm_integral_le_of_norm_le_const (fun t _ => hm t)) (norm_nonneg _)).trans ?_
  apply le_of_le_of_eq (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hd (by positivity)) (norm_nonneg _))
  rw [sub_zero, abs_of_pos (show 0 < 2 * π by positivity), norm_neg,
    norm_inv, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat]
  field_simp
  ring

lemma dip_bound (hf : BallFn r f) : ∃ B, ∀ z, ‖dip r f z‖ ≤ B := by
  obtain ⟨B, hB⟩ := hf.compact.exists_bound_of_continuous hf.smooth.continuous
  exact ⟨_, norm_dip hr hf hB⟩

end Primitive

lemma dq_compact (hf : HasCompactSupport f) :
    HasCompactSupport (dq p f) :=
  hf.of_isClosed_subset (isClosed_tsupport _) (dq_support _)

private lemma sq_integrable (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Integrable (fun z => ‖f z‖ ^ 2) := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact hf.continuous.norm.pow 2
  exact hc.comp_left (g := fun x => ‖x‖ ^ 2) (by simp)

open Complex

lemma energy_dq (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    (∫ z, ‖dq Plane.plus f z‖ ^ 2) = ∫ z, ‖dq Plane.minus f z‖ ^ 2 := by
  have fi (L : ℂ →L[ℝ] ℝ) : Fine (L ∘ f) univ :=
    Fine.lip isOpen_univ (locallyLipschitzOn_univ.mpr
      (((L.contDiff.comp hf).of_le (by simp)).locallyLipschitz))
  rw [← sub_eq_zero, ← integral_sub
    (sq_integrable (smooth_dq _ hf) (dq_compact _ hc))
    (sq_integrable (smooth_dq _ hf) (dq_compact _ hc))]
  have w := (fi reCLM).wedge (fi imCLM) isOpen_univ hc (subset_univ _) (by
    intro z hz
    rw [Function.comp_apply, image_eq_zero_of_notMem_tsupport hz.2, map_zero]; rfl) 1 I
  rw [setIntegral_univ] at w
  rw [← w]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [dq, dq, ← Plane.det, (reCLM.hasFDerivAt.comp z
    (hf.differentiable (by simp) z).hasFDerivAt).fderiv, (imCLM.hasFDerivAt.comp z
    (hf.differentiable (by simp) z).hasFDerivAt).fderiv]
  change LinearMap.det (fderiv ℝ f z).toLinearMap = _
  rw [← LinearMap.det_toMatrix basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]

lemma ink_integrable {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport u) : Integrable (ink u) := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact (hu.continuous_fderiv (by simp)).norm.pow 2
  exact (hc.fderiv ℝ).comp_left (g := fun x => ‖x‖ ^ 2) (by simp)

private lemma energy_cut (hf : ContDiff ℝ ∞ f) {B : ℝ} (hb : ∀ z, ‖f z‖ ≤ B)
    (hm : BallFn r (dq Plane.minus f))
    {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hi : ∀ z ∈ closedBall (0:ℂ) r, φ =ᶠ[𝓝 z] 1) :
    (∫ z in closedBall (0:ℂ) r, ‖dq Plane.plus f z‖ ^ 2) ≤
    (∫ z, ‖dq Plane.minus f z‖ ^ 2) + B^2 * inkpot φ := by
  let u := ofRealCLM ∘ φ
  have hu : ContDiff ℝ ∞ u := ofRealCLM.contDiff.comp hφ
  have hu' : HasCompactSupport u := hc.comp_left (map_zero ofRealCLM)
  have hin (p : ProbeD) {z} (hz : z ∈ closedBall (0:ℂ) r) :
      dq p (f * u) z = dq p f z := by
    have eq : f * u =ᶠ[𝓝 z] f := (hi z hz).mono fun w hw => by simp [u, hw]
    rw [dq, eq.fderiv_eq]; rfl
  have cmp := hu'.mul_left (f := f)
  have ha (p : ProbeD) : Integrable (fun z => ‖dq p (f * u) z‖^2) :=
    sq_integrable (smooth_dq p (hf.mul hu)) (dq_compact p cmp)
  rw [setIntegral_congr_fun measurableSet_closedBall
    (g := fun z => ‖dq Plane.plus (f * u) z‖ ^ 2) (fun z hz => by simp [hin _ hz])]
  refine (setIntegral_le_integral (ha _) (ae_of_all _ fun _ => sq_nonneg _)).trans ?_
  have i := sq_integrable hm.1 hm.compact
  have j := (ink_integrable hφ hc).const_mul (B^2)
  rw [energy_dq (f := f * u) (hf.mul hu) cmp, inkpot, ← integral_const_mul, ← integral_add i j]
  refine integral_mono (ha _) (i.add j) fun z => ?_
  simp only [ink]
  by_cases hz : z ∈ closedBall (0:ℂ) r
  · rw [hin _ hz]; exact le_add_of_nonneg_right (by positivity)
  rw [dq_mul _ hf hu, Pi.add_apply, Pi.mul_apply, Pi.mul_apply, hm.out
    (not_le.mp (mt mem_closedBall_zero_iff.mpr hz))]
  simp only [zero_mul, add_zero, norm_mul, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_add, ← mul_pow]
  have := (norm_nonneg _).trans (hb z)
  gcongr
  · exact hb _
  refine (Plane.minus_le _).trans ?_
  rw [(ofRealCLM.hasFDerivAt.comp z (hφ.differentiable (by simp) z).hasFDerivAt).fderiv]
  exact (ofRealCLM.comp _).opNorm_le_bound (norm_nonneg _) fun z => by
    rw [ContinuousLinearMap.comp_apply, ofRealCLM_apply, norm_real]
    exact ContinuousLinearMap.le_opNorm _ _

lemma energy_le (hf : ContDiff ℝ ∞ f) (hb : ∃ B, ∀ z, ‖f z‖ ≤ B)
    (hm : BallFn r (dq Plane.minus f)) :
    (∫ z in closedBall (0:ℂ) r, ‖dq Plane.plus f z‖ ^ 2) ≤
    ∫ z in closedBall (0:ℂ) r, ‖dq Plane.minus f z‖ ^ 2 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (f := fun z => ‖dq Plane.minus f z‖ ^ 2)
    (fun z hz => by simp [hm.out (not_le.mp (mt mem_closedBall_zero_iff.mpr hz))])]
  obtain ⟨B, hb⟩ := hb
  obtain ⟨C, _, hC⟩ := cutoff_log
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨s,hs⟩ := exists_gt (max 0 (B^2 * C / ε))
  have hs' : 0 < s := lt_of_le_of_lt (le_max_left ..) hs
  obtain ⟨φ, hφ, hr, h⟩ := hC (a := r) (b := r + s) (by linarith) 0
  have hi := fun z (hz : z ∈ closedBall (0:ℂ) r) =>
    hr.inner (lt_of_le_of_lt hz (by linarith [Real.add_one_le_exp r]))
  refine (energy_cut hf hb hm hφ hr.compact hi).trans ?_
  gcongr
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg B)).trans ?_
  rw [add_sub_cancel_left, ← mul_div_assoc, div_le_iff₀ hs', mul_comm ε]
  exact (div_le_iff₀ hε).mp ((le_max_right ..).trans hs.le)

def charge (r : ℝ) (f : ℂ → ℂ) : ℝ :=
  lpNorm f 2 (volume.restrict (closedBall 0 r))

lemma charge_nonneg : 0 ≤ charge r f := lpNorm_nonneg

lemma charge_zero : charge r 0 = 0 := lpNorm_zero ..

lemma charge_formula (hf : ContDiff ℝ ∞ f) :
    charge r f =
      (∫ z in closedBall (0:ℂ) r, ‖f z‖ ^ 2) ^ (1 / 2 : ℝ) := by
  rw [charge, lpNorm_eq_integral_norm_rpow_toReal (by simp) (by simp)
    hf.continuous.aestronglyMeasurable]
  norm_num

private lemma nice (hf : ContDiff ℝ ∞ f) :
    MemLp f 2 (volume.restrict (closedBall 0 r)) :=
  (memLp_two_iff_integrable_sq_norm hf.continuous.aestronglyMeasurable).mpr
    ((hf.continuous.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall ..))

lemma charge_add (hf : ContDiff ℝ ∞ f) :
    charge r (f+g) ≤ charge r f + charge r g :=
  lpNorm_add_le (nice hf) (by norm_num)

lemma charge_pos (hf : ContDiff ℝ ∞ f) (hr : 0 < r) (h : ∀ z, f z ≠ 0) :
    0 < charge r f := by
  have : NeZero (volume.restrict (closedBall (0:ℂ) r)) :=
    ⟨Measure.restrict_eq_zero.not.mpr (measure_closedBall_pos (μ := volume) _ hr).ne'⟩
  refine charge_nonneg.lt_of_ne' (fun e => ?_)
  obtain ⟨z,hz⟩ := ((lpNorm_eq_zero (nice hf) (by simp)).mp e).exists
  exact h z hz

lemma charge_mul (hg : ContDiff ℝ ∞ g) {B : ℝ} (hb : ∀ z, ‖f z‖ ≤ B) :
    charge r (f * g) ≤ B * charge r g := by
  let μ := volume.restrict (closedBall (0:ℂ) r)
  have e : lpNorm (B • fun z => ‖g z‖) 2 μ = B * charge r g := by
    rw [lpNorm_const_smul, lpNorm_norm hg.continuous.aestronglyMeasurable]
    simp [Real.norm_of_nonneg ((norm_nonneg _).trans (hb 0)), charge, μ]
  refine (lpNorm_mono_real ((nice hg).norm.const_smul B) (fun z => ?_)).trans_eq e
  rw [Pi.mul_apply, norm_mul]
  exact mul_le_mul_of_nonneg_right (hb z) (norm_nonneg _)

lemma charge_plus (hf : ContDiff ℝ ∞ f) (hb : ∃ B, ∀ z, ‖f z‖ ≤ B)
    (hm : BallFn r (dq Plane.minus f)) :
    charge r (dq Plane.plus f) ≤ charge r (dq Plane.minus f) := by
  rw [charge_formula (smooth_dq _ hf), charge_formula hm.smooth]
  exact Real.rpow_le_rpow (by positivity) (energy_le hf hb hm) (by norm_num)

lemma l1_ball (hf : BallFn r f) :
    (∫ z, ‖f z‖) ≤ (volume.real (closedBall (0:ℂ) r)) ^ (1 / 2 : ℝ) * charge r f := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun z hz => by rw [hf.out (not_le.mp (mt mem_closedBall_zero_iff.mpr hz)), norm_zero]),
    charge_formula hf.1]
  let μ := volume.restrict (closedBall (0:ℂ) r)
  have : IsFiniteMeasure μ :=
    ⟨by simpa [μ] using (isCompact_closedBall (0:ℂ) r).measure_lt_top (μ := volume)⟩
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ)
    (f := fun _ => 1) (g := fun z => ‖f z‖)
    Real.HolderConjugate.two_two (ae_of_all _ fun _ => zero_le_one)
    (ae_of_all _ fun _ => norm_nonneg _) (memLp_const _) (by
      rw [ENNReal.ofReal_ofNat]
      exact (nice hf.1).norm)
  simpa [μ] using h
-- Elementary sup norm control by L¹ of mixed derivative via iterated
-- fundamental theorem, using mathlib as in its Sobolev inequality.
private lemma line_le (hf : BallFn r f) {v : ℂ} (hv : ‖v‖ = 1) (z : ℂ) :
    ‖f z‖ₑ ≤ ∫⁻ t : ℝ, ‖dq (probeD v) f (z + t • v)‖ₑ := by
  let l := fun t : ℝ => z + t • v
  have i : Isometry l := isometry_iff_dist_eq.mpr fun t s => by
    rw [dist_eq_norm, dist_eq_norm]
    dsimp only [l]
    rw [add_sub_add_left_eq_sub, ← sub_smul, norm_smul, hv, mul_one]
  have s : ContDiff ℝ 1 (f ∘ l) := (hf.smooth.of_le (by simp)).comp
    (contDiff_const.add (contDiff_id.smul contDiff_const))
  have d (t) : deriv (f ∘ l) t = dq (probeD v) f (z + t • v) := by
    have dl : HasDerivAt l v t := by
      simpa only [one_smul] using (((hasDerivAt_id' t).smul_const v).const_add z)
    exact ((hf.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t dl).deriv
  have h := HasCompactSupport.enorm_le_lintegral_Ici_deriv s
    (hf.compact.comp_isClosedEmbedding i.isClosedEmbedding) 0
  simp_rw [d] at h
  simpa [l] using h.trans (setLIntegral_le_lintegral _ _)

lemma sup_bound (hf : BallFn r f) (z : ℂ) :
    ‖f z‖ ≤ (volume.real (closedBall (0:ℂ) r)) ^ (1 / 2 : ℝ) *
      charge r (dq (probeD I) (dq (probeD 1) f)) := by
  let u := dq (probeD I) (dq (probeD 1) f)
  have hu : BallFn r u := (hf.der _).der _
  refine le_trans ?_ (l1_ball hu)
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
    ofReal_integral_norm_eq_lintegral_enorm
      (hu.smooth.continuous.integrable_of_hasCompactSupport hu.compact), ofReal_norm,
    ← lintegral_add_left_eq_self _ z]
  have m : Measurable (fun w => ‖u (z+w)‖ₑ) :=
    (hu.smooth.continuous.measurable.comp (measurable_const.add measurable_id)).enorm
  let e := measurableEquivRealProd.symm
  have pe : MeasurePreserving e volume volume := volume_preserving_equiv_real_prod.symm _
  rw [← pe.lintegral_comp m, Measure.volume_eq_prod,
    lintegral_prod (fun a => ‖u (z + e a)‖ₑ) (m.comp e.measurable).aemeasurable]
  refine (line_le hf norm_one z).trans <| lintegral_mono fun s =>
    (line_le (hf.der _) norm_I _).trans (lintegral_mono fun t => ?_)
  have eq : z + e (s,t) = z + s • (1:ℂ) + t • I := by
    change z + (⟨s,t⟩ : ℂ) = _
    apply Complex.ext <;> simp
  change ‖u _‖ₑ ≤ ‖u (z + e (s,t))‖ₑ
  rw [eq]

@[expose] def beat (r : ℝ) (f : ℂ → ℂ) := dq Plane.plus (dip r f)

lemma beat_smooth (hr : 0 < r) (hf : BallFn r f) : ContDiff ℝ ∞ (beat r f) :=
  smooth_dq _ (dip_smooth hr hf)

lemma beat_dq (hr : 0 < r) (hf : BallFn r f) :
    dq p (beat r f) = beat r (dq p f) := by
  rw [beat, beat, dq_comm_plus _ (dip_smooth hr hf), dq_dip _ hr hf]

lemma charge_beat (hr : 0 < r) (hf : BallFn r f) :
    charge r (beat r f) ≤ charge r f :=
  (charge_plus (dip_smooth hr hf) (dip_bound hr hf)
    (by rw [minus_dip hr hf]; exact hf)).trans_eq (by rw [minus_dip hr hf])

structure Dust (r : ℝ) (u : ℕ → ℂ → ℂ) : Prop where
  smooth n : ContDiff ℝ ∞ (u n)
  sum : Summable (fun n => charge r (u n))

def Tame (r : ℝ) : ℕ → (ℕ → ℂ → ℂ) → Prop
  | 0, u => Dust r u
  | m+1, u => Tame r m u ∧ ∀ p, Tame r m (fun n => dq p (u n))

variable {m : ℕ} {u v : ℕ → ℂ → ℂ}

lemma Tame.dust (h : Tame r m u) : Dust r u := by
  induction m with
  | zero => simpa [Tame] using h
  | succ m ih => rw [Tame] at h; exact ih h.1

lemma Tame.add (hu : Tame r m u) (hv : Tame r m v) :
    Tame r m (fun n => u n + v n) := by
  induction m generalizing u v with
  | zero =>
    rw [Tame] at *
    exact ⟨fun n => (hu.smooth n).add (hv.smooth n),
      (hu.sum.add hv.sum).of_nonneg_of_le (fun _ => charge_nonneg)
        fun n => charge_add (hu.smooth n)⟩
  | succ m ih =>
    rw [Tame] at hu hv ⊢
    refine ⟨ih hu.1 hv.1, fun p => ?_⟩
    simp_rw [fun n => dq_add p (hu.1.dust.smooth n) (hv.1.dust.smooth n)]
    exact ih (hu.2 p) (hv.2 p)

lemma Tame.mul (hu : Tame r m u) (hf : BallFn r f) :
    Tame r m (fun n => f * u n) := by
  induction m generalizing u f with
  | zero =>
    rw [Tame] at hu ⊢
    obtain ⟨B,hb⟩ := hf.compact.exists_bound_of_continuous hf.smooth.continuous
    exact ⟨fun n => hf.smooth.mul (hu.smooth n),
      (hu.sum.mul_left B).of_nonneg_of_le (fun _ => charge_nonneg)
        fun n => charge_mul (hu.smooth n) hb⟩
  | succ m ih =>
    rw [Tame] at hu ⊢
    refine ⟨ih hu.1 hf, fun p => ?_⟩
    simp_rw [fun n => dq_mul p hf.smooth (hu.1.dust.smooth n)]
    exact (ih (hu.2 p) hf).add (ih hu.1 (hf.der p))

lemma Tame.beats (hr : 0 < r) (hu : Tame r m u) (hb : ∀ n, BallFn r (u n)) :
    Tame r m (fun n => beat r (u n)) := by
  induction m generalizing u with
  | zero =>
    rw [Tame] at hu ⊢
    exact ⟨fun n => beat_smooth hr (hb n),
      hu.sum.of_nonneg_of_le (fun _ => charge_nonneg) fun n => charge_beat hr (hb n)⟩
  | succ m ih =>
    rw [Tame] at hu ⊢
    refine ⟨ih hu.1 hb, fun p => ?_⟩
    simp_rw [fun n => beat_dq p hr (hb n)]
    exact ih (hu.2 p) (fun n => (hb n).der _)

private lemma contract {a b : ℕ → ℝ} {k : ℝ} (hk : k < 1)
    (hs : Summable b) (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n)
    (h : ∀ n, a (n+1) ≤ k * a n + b n) : Summable a := by
  refine summable_of_sum_range_le ha (c := (a 0 + ∑' n, b n) / (1 - k)) fun m => ?_
  rw [le_div_iff₀ (by linarith : 0 < 1 - k)]
  have hm := Finset.sum_le_sum (s := Finset.range m) (fun n _ => h n)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hm
  linarith [Finset.sum_range_succ' a m, Finset.sum_range_succ a m,
    hs.sum_le_tsum (Finset.range m) (fun n _ => hb n), ha m]

theorem Tame.recurrence {k : ℝ} (hk : k < 1)
    (hr : 0 < r) (hf : BallFn r f) (hb : ∀ z, ‖f z‖ ≤ k)
    (hu : ∀ n, BallFn r (u n)) (hv : Tame r m v)
    (h : ∀ n, u (n+1) = f * beat r (u n) + v n) :
    Tame r m u := by
  induction m generalizing u v with
  | zero =>
    rw [Tame] at hv ⊢
    refine ⟨fun n => (hu n).smooth, contract hk hv.sum (fun _ => charge_nonneg)
      (fun _ => charge_nonneg) fun n => ?_⟩
    rw [h]
    refine (charge_add (hf.smooth.mul (beat_smooth hr (hu n)))).trans ?_
    gcongr
    exact (charge_mul (beat_smooth hr (hu n)) hb).trans (mul_le_mul_of_nonneg_left
      (charge_beat hr (hu n)) ((norm_nonneg _).trans (hb 0)))
  | succ m ih =>
    rw [Tame] at hv ⊢
    have h0 := ih hu hv.1 h
    refine ⟨h0, fun p => ih (fun n => (hu n).der p)
      (((h0.beats hr hu).mul (hf.der p)).add (hv.2 p)) fun n => ?_⟩
    rw [h, dq_add _ _ (hv.1.dust.smooth _), dq_mul _ hf.smooth (beat_smooth hr (hu n)),
      beat_dq _ hr (hu n), add_assoc]
    exact hf.smooth.mul (beat_smooth hr (hu n))

lemma tame_zero : Tame r m (fun _ => 0) := by
  induction m with
  | zero =>
    rw [Tame]
    exact ⟨fun _ => contDiff_const, by simp_rw [charge_zero]; exact summable_zero⟩
  | succ m ih =>
    rw [Tame]
    refine ⟨ih, fun p => ?_⟩
    have : dq p 0 = 0 := by ext1 z; simp [dq]
    simpa only [this] using ih

structure TameBall (r : ℝ) (u : ℕ → ℂ → ℂ) : Prop where
  good n : BallFn r (u n)
  all m : Tame r m u

lemma TameBall.der (hu : TameBall r u) : TameBall r (fun n => dq p (u n)) := by
  refine ⟨fun n => (hu.good n).der p, fun m => ?_⟩
  have h := hu.all (m+1)
  rw [Tame] at h
  exact h.2 p

lemma TameBall.bound (hu : TameBall r u) :
    ∃ b : ℕ → ℝ, Summable b ∧ ∀ n z, ‖u n z‖ ≤ b n :=
  ⟨_, (((hu.der _).der _).all 0).dust.sum.mul_left _, fun n => sup_bound (hu.good n)⟩

lemma TameBall.dip_bound (hu : TameBall r u) (hr : 0 < r) :
    ∃ b : ℕ → ℝ, Summable b ∧ ∀ n z, ‖dip r (u n) z‖ ≤ b n := by
  obtain ⟨_,hb,h⟩ := hu.bound
  exact ⟨_, hb.mul_left _, fun n => norm_dip hr (hu.good n) (h n)⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus
