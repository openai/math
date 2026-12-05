module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

namespace OAI

/-!
One-dimensional Fourier coefficients for functions supported in (−½,½)
and the scaled profiles used in extension operators.
-/

public section
noncomputable section
namespace Yamabe.Boundary.Poisson

open Filter MeasureTheory Set
open scoped ContDiff Real ComplexConjugate

structure Cut (f : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  sub : tsupport f ⊆ Ioo (-(1/2)) (1/2)

variable {f : ℝ → ℝ}

lemma Cut.der (hf : Cut f) : Cut (deriv f) where
  smooth := ContDiff.deriv' (by simpa using hf.smooth)
  sub := (tsupport_deriv_subset).trans hf.sub

lemma Cut.zero (hf : Cut f) {t} (ht : t ∉ Ioo (-(1/2)) (1/2)) : f t = 0 := by
  by_contra h
  exact ht (hf.sub (subset_tsupport _ h))

private def a : ℝ := -(1/2)

private lemma a_add : a + 1 = 1/2 := by norm_num [a]

private lemma Cut.ct (hf : Cut f) : Continuous (fun t => (f t : ℂ)) :=
  Complex.continuous_ofReal.comp hf.smooth.continuous

private def lift (f : ℝ → ℝ) : AddCircle (1 : ℝ) → ℂ :=
  AddCircle.liftIoc 1 a (fun t => (f t : ℂ))

def coeff (f : ℝ → ℝ) (n : ℤ) : ℂ :=
  fourierCoeff (lift f) n

private lemma lift_ct (hf : Cut f) : Continuous (lift f) := by
  apply AddCircle.liftIoc_continuous _
    (hf.ct.continuousOn)
  rw [a_add, hf.zero (t := a) (by simp [a]), hf.zero (t := 1/2) (by simp)]

private lemma lift_coe {t} (ht : t ∈ Ioc a (a+1)) :
    lift f t = (f t : ℂ) :=
  AddCircle.liftIoc_coe_apply ht

private lemma coeff_int (f) (n) : coeff f n =
    ∫ t in a..a+1, fourier (-n) (t : AddCircle (1 : ℝ)) * (f t : ℂ) := by
  rw [coeff, fourierCoeff_eq_intervalIntegral _ _ a, div_one, one_smul,
      intervalIntegral.integral_of_le (by linarith : a ≤ a+1),
      intervalIntegral.integral_of_le (by linarith : a ≤ a+1)]
  exact setIntegral_congr_fun measurableSet_Ioc fun t ht => by rw [lift_coe ht]; rfl

lemma coeff_neg (f) (n) : coeff f (-n) = conj (coeff f n) := by
  rw [coeff_int, coeff_int, intervalIntegral.integral_of_le (by linarith : a ≤ a+1),
      intervalIntegral.integral_of_le (by linarith : a ≤ a+1), ← integral_conj]
  simp only [fourier_neg, map_mul, Complex.conj_ofReal]

lemma Cut.coeff_sq (hf : Cut f) :
    HasSum (fun n => ‖coeff f n‖ ^ 2) (∫ t in (-(1/2) : ℝ)..(1/2), f t ^ 2) := by
  let g := fun t => (f t : ℂ)
  have hc : Continuous g := hf.ct
  have hm : MemLp g 2 (volume.restrict (Ioc a (a+1))) :=
    (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
      ((hc.norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  unfold coeff lift
  simp_rw [fourierCoeff_liftIoc_eq]
  change HasSum _ (∫ t in a..(1/2), f t ^ 2)
  rw [← a_add]
  have h := hasSum_sq_fourierCoeffOn (by linarith : a < a+1) hm
  simpa [g, sq_abs] using h

lemma Cut.coeff_der (hf : Cut f) (n) :
    coeff (deriv f) n = ((2 * π * (n : ℝ) : ℝ) : ℂ) * Complex.I * coeff f n := by
  let e := fun t : ℝ => fourier (-n) (t : AddCircle (1 : ℝ))
  let s := ((2 * π * (n : ℝ) : ℝ) : ℂ) * Complex.I
  have de (t) : HasDerivAt e (-s * e t) t := by
    convert hasDerivAt_fourier_neg 1 n t using 1
    unfold s e
    push_cast
    ring
  have df (t) : HasDerivAt (fun t => (f t : ℂ)) ((deriv f t : ℝ) : ℂ) t :=
    ((hf.smooth.differentiable (by simp) t).hasDerivAt).ofReal_comp
  have ec : Continuous e := continuous_iff_continuousAt.mpr fun t => (de t).continuousAt
  have h0 : f a = 0 := hf.zero (by simp [a])
  have h1 : f (a+1) = 0 := hf.zero (by simp [a_add])
  rw [coeff_int, coeff_int, intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun t _ => de t) (fun t _ => df t)
    ((continuous_const.mul ec).intervalIntegrable ..)
    (hf.der.ct.intervalIntegrable ..)]
  simp only [h0, h1, Complex.ofReal_zero, mul_zero, sub_self,
    mul_assoc (-s), intervalIntegral.integral_const_mul]
  rw [zero_sub, neg_mul, neg_neg]

private lemma coeff_summable (hf : Cut f) : Summable (coeff f) := by
  have h : Summable (fun n : ℤ => 1 / (n : ℝ)^2) :=
    Real.summable_one_div_int_pow.mpr (by decide)
  refine (hf.der.coeff_sq.summable.add h).of_norm_bounded_eventually ?_
  filter_upwards [eventually_cofinite_ne (0 : ℤ)] with n hn
  have hp : 0 < |(n : ℝ)| := abs_pos.mpr (by exact_mod_cast hn)
  have hle : |(n : ℝ)| * ‖coeff f n‖ ≤ ‖coeff (deriv f) n‖ := by
    rw [hf.coeff_der, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hp.le
      (le_trans (by linarith [Real.two_le_pi] : 1 ≤ 2*π) (le_abs_self _))) (norm_nonneg _)
  apply le_trans ((le_inv_mul_iff₀ hp).mpr hle)
  rw [← sq_abs (n : ℝ), one_div, ← inv_pow]
  nlinarith [sq_nonneg (|(n : ℝ)|⁻¹ - ‖coeff (deriv f) n‖)]

lemma Cut.synth (hf : Cut f) {t : ℝ} (ht : |t| < 1/2) :
    HasSum (fun n : ℤ => coeff f n *
      ((Real.cos (2*π*n*t) : ℂ) + (Real.sin (2*π*n*t) : ℂ) * Complex.I)) (f t : ℂ) := by
  let F : C(AddCircle (1 : ℝ), ℂ) := ⟨lift f, lift_ct hf⟩
  have h := has_pointwise_sum_fourier_series_of_summable (f := F) (coeff_summable hf)
    (t : AddCircle (1 : ℝ))
  change HasSum (fun n => coeff f n * fourier n (t : AddCircle (1 : ℝ))) (lift f t) at h
  have ht' : t ∈ Ioc a (a+1) := by
    rw [a_add]
    exact ⟨(abs_lt.mp ht).1, (abs_lt.mp ht).2.le⟩
  rw [lift_coe ht'] at h
  refine h.congr_fun fun n => ?_
  rw [fourier_coe_apply]
  push_cast
  rw [← Complex.exp_mul_I]
  congr 2
  ring

lemma coeff_add_mul {g h : ℝ → ℝ} (hg : Cut g) (hh : Cut h) {r : ℝ}
    (he : ∀ t, f t = g t + r * h t) (n) :
    coeff f n = coeff g n + (r : ℂ) * coeff h n := by
  have e : Continuous (fun t : ℝ => fourier (-n) (t : AddCircle (1 : ℝ))) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_fourier_neg 1 n t).continuousAt
  rw [coeff_int, coeff_int, coeff_int, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add]
  · apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [he]
    push_cast
    ring
  · exact (e.mul hg.ct).intervalIntegrable ..
  · exact (continuous_const.mul (e.mul hh.ct)).intervalIntegrable ..

lemma Cut.mul {g : ℝ → ℝ} (hf : Cut f) (hg : ContDiff ℝ ∞ g) :
    Cut (fun t => f t * g t) where
  smooth := hf.smooth.mul hg
  sub := (tsupport_mul_subset_left ..).trans hf.sub

lemma exists_cut :
    ∃ χ : ℝ → ℝ, Cut χ ∧ ∀ t, |t| ≤ 1/4 → χ t = 1 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1/4, 1/3, by norm_num, by norm_num⟩
  refine ⟨b, ⟨b.contDiff, ?_⟩, fun t ht => ?_⟩
  · rw [b.tsupport_eq]
    intro t ht
    have : |t| ≤ 1/3 := by simpa [b] using ht
    exact abs_lt.mp (this.trans_lt (by norm_num))
  · exact b.one_of_mem_closedBall (by simpa [b] using ht)

structure Profile (φ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  left : ∃ c : ℝ, ∀ t, t < -2 → φ t = c * Real.exp t
  right : ∃ c : ℝ, ∀ t, 2 < t → φ t = c * Real.exp (-t)

variable {φ χ : ℝ → ℝ}

lemma Cut.profile (hf : Cut f) : Profile f where
  smooth := hf.smooth
  left := ⟨0, fun _ ht => by rw [zero_mul]; exact hf.zero (fun h => by linarith [h.1])⟩
  right := ⟨0, fun _ ht => by rw [zero_mul]; exact hf.zero (fun h => by linarith [h.2])⟩

open scoped Topology

lemma Profile.der (hφ : Profile φ) : Profile (deriv φ) where
  smooth := ContDiff.deriv' (by simpa using hφ.smooth)
  left := by
    obtain ⟨c, h⟩ := hφ.left
    refine ⟨c, fun t ht => ?_⟩
    have he : φ =ᶠ[𝓝 t] (fun u => c * Real.exp u) :=
      eventually_of_mem (gt_mem_nhds ht) (fun _ => h _)
    rw [he.deriv_eq]
    exact ((Real.hasDerivAt_exp t).const_mul c).deriv
  right := by
    obtain ⟨c, h⟩ := hφ.right
    refine ⟨-c, fun t ht => ?_⟩
    have he : φ =ᶠ[𝓝 t] (fun u => c * Real.exp (-u)) :=
      eventually_of_mem (lt_mem_nhds ht) (fun _ => h _)
    rw [he.deriv_eq]
    simpa using ((hasDerivAt_id' t).neg.exp.const_mul c).deriv

lemma exists_profile_exp (r : ℝ) (hr : r = 1 ∨ r = -1) :
    ∃ φ : ℝ → ℝ, Profile φ ∧ ∀ t, r*t ≤ 1 → φ t = Real.exp (r*t) := by
  let φ (t) := Real.smoothTransition (2 - r*t) * Real.exp (r*t)
  have good (t) (ht : r*t ≤ 1) : φ t = Real.exp (r*t) := by
    unfold φ
    rw [Real.smoothTransition.one_of_one_le (by linarith), one_mul]
  have other (t) (ht : 2 ≤ r*t) : φ t = 0 := by
    unfold φ
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  refine ⟨φ, ⟨?_, ?_, ?_⟩, good⟩
  · exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul (by fun_prop)
  · rcases hr with rfl | rfl
    · exact ⟨1, fun t ht => by rw [good _ (by linarith), one_mul, one_mul]⟩
    · exact ⟨0, fun t ht => by rw [other _ (by linarith), zero_mul]⟩
  · rcases hr with rfl | rfl
    · exact ⟨0, fun t ht => by rw [other _ (by linarith), zero_mul]⟩
    · exact ⟨1, fun t ht => by rw [good _ (by linarith), neg_one_mul, one_mul]⟩

private lemma Profile.integrable (hφ : Profile φ) : Integrable (fun t => φ t ^ 2) := by
  rw [← integrableOn_univ]
  have hs : Iic (-3 : ℝ) ∪ Icc (-3) 3 ∪ Ioi 3 = univ := by
    ext; simp
  rw [← hs]
  have e (u : ℝ) : Real.exp (2*u) = Real.exp u ^ 2 := by rw [two_mul, Real.exp_add, sq]
  refine (.union (.union ?_ ((hφ.smooth.continuous.pow 2).integrableOn_Icc)) ?_)
  · obtain ⟨c, h⟩ := hφ.left
    have hi : IntegrableOn (fun t => c^2 * Real.exp (2*t)) (Iic (-3)) :=
      (integrableOn_exp_mul_Iic (by norm_num : (0:ℝ)<2) _).const_mul _
    refine hi.congr_fun ?_ measurableSet_Iic
    intro t ht
    change t ≤ -3 at ht
    dsimp only
    rw [h _ (by linarith), mul_pow, e]
  · obtain ⟨c, h⟩ := hφ.right
    have hi : IntegrableOn (fun t => c^2 * Real.exp (-2*t)) (Ioi 3) :=
      (integrableOn_exp_mul_Ioi (by norm_num : (-2:ℝ)<0) _).const_mul _
    refine hi.congr_fun ?_ measurableSet_Ioi
    intro t ht
    change 3 < t at ht
    dsimp only
    rw [h _ (by linarith), mul_pow, ← e, mul_neg, neg_mul]

@[expose] def profileAt (χ φ : ℝ → ℝ) (r t : ℝ) : ℝ := χ t * φ (r*t)

lemma cut_profileAt (hc : Cut χ) (hp : Profile φ) (r) :
    Cut (profileAt χ φ r) :=
  hc.mul (hp.smooth.comp (contDiff_const.mul contDiff_id))

lemma coeff_profileAt_der (hc : Cut χ) (hp : Profile φ) (r) (n) :
    coeff (profileAt (deriv χ) φ r) n + r * coeff (profileAt χ (deriv φ) r) n =
      (((2 * π * (n : ℝ)) : ℝ) : ℂ) * Complex.I * coeff (profileAt χ φ r) n := by
  rw [← (cut_profileAt hc hp r).coeff_der n]
  refine (coeff_add_mul (cut_profileAt hc.der hp r) (cut_profileAt hc hp.der r) ?_ _).symm
  intro t
  unfold profileAt
  have hc' := (hc.smooth.differentiable (by simp) t).hasDerivAt
  have hp' := (hp.smooth.differentiable (by simp) (r*t)).hasDerivAt.comp t
    ((hasDerivAt_id' t).const_mul r)
  have h := (hc'.mul hp').deriv
  simp only [Pi.mul_def, Function.comp_def, mul_one] at h
  rw [h]
  ring

lemma coeff_profileAt_bound (hc : Cut χ) (hp : Profile φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → ∀ S : Finset ℤ,
      ∑ n ∈ S, ‖coeff (profileAt χ φ r) n‖ ^ 2 ≤ C * r⁻¹ := by
  have hab : a ≤ 1/2 := by norm_num [a]
  obtain ⟨x, _, hx⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab)
    (hc.smooth.continuous.pow 2).continuousOn
  refine ⟨χ x ^ 2 * ∫ t, φ t ^ 2,
    mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _), fun r hr S => ?_⟩
  have hcut := cut_profileAt hc hp r
  have hf : Continuous (fun t => φ (r*t) ^ 2) :=
    (hp.smooth.continuous.comp (continuous_const.mul continuous_id)).pow _
  calc
    _ ≤ ∫ t in a..(1/2), profileAt χ φ r t ^ 2 :=
      (hcut.coeff_sq.summable.sum_le_tsum S (fun _ _ => sq_nonneg _)).trans_eq
        hcut.coeff_sq.tsum_eq
    _ ≤ ∫ t in a..(1/2), χ x ^ 2 * φ (r*t) ^ 2 := by
      refine intervalIntegral.integral_mono_on hab
        ((hcut.smooth.continuous.pow 2).intervalIntegrable ..)
        ((continuous_const.mul hf).intervalIntegrable ..) (fun t ht => ?_)
      rw [profileAt, mul_pow]
      exact mul_le_mul_of_nonneg_right (hx ht) (sq_nonneg _)
    _ ≤ _ := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_left (fun u => φ u ^ 2) hr.ne',
        intervalIntegral.integral_of_le (mul_le_mul_of_nonneg_left hab hr.le), smul_eq_mul,
        mul_assoc (χ x ^ 2), mul_comm _ r⁻¹]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (setIntegral_le_integral hp.integrable (Eventually.of_forall fun _ => sq_nonneg _))
        (by positivity)) (sq_nonneg _)

end Yamabe.Boundary.Poisson

end

end

end OAI
