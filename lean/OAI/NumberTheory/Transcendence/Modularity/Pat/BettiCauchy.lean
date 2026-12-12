module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Probability.Distributions.Cauchy

/-!
# Boundary Cauchy transform (higher poles, Lebesgue)

This file: purely analytic facts about
`∫ x, f x / (x-z)^(m+2)`.
For bounded continuous input this gives a holomorphic function
in the upper half plane, vanishing at infinity (as height increases).
Simultaneous vanishing for f and conj f detects constants.

This differs from Mathlib's measure resolvent transform (simple pole,
positive measure); use the same parametric differentiation API.
For the absolute kernel squared use Mathlib's Cauchy density.
-/

@[expose] public section
noncomputable section

open scoped ComplexConjugate
open Complex Filter Topology MeasureTheory

namespace OAI.NumberTheory.Transcendence.BoundaryCauchy

def kernel (m : ℕ) (z : ℂ) (x : ℝ) : ℂ := ((x - z) ^ (m + 2))⁻¹

def transform (m : ℕ) (f : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ x, f x * kernel m z x

open scoped Real NNReal BoundedContinuousFunction

variable {m : ℕ} {z w : ℂ}

theorem lower (z : ℂ) (x : ℝ) : z.im ≤ ‖x - z‖ := by
  simpa [norm_sub_rev] using im_le_norm (z - x)

theorem nonzero (hz : 0 < z.im) (x : ℝ) : x - z ≠ 0 :=
  norm_pos_iff.mp (hz.trans_le (lower ..))

theorem continuous_kernel (hz : 0 < z.im) : Continuous (kernel m z) :=
  ((continuous_ofReal.sub continuous_const).pow _).inv₀ fun x => pow_ne_zero _ (nonzero hz x)

theorem bound (hz : 0 < z.im) (m : ℕ) (x : ℝ) :
    ‖kernel m z x‖ ≤ (z.im ^ m)⁻¹ * ‖kernel 0 z x‖ := by
  rw [kernel, kernel, norm_inv, norm_inv, norm_pow, norm_pow, pow_add, mul_inv]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ (pow_pos hz _)
    (pow_le_pow_left₀ hz.le (lower ..) _)) (by positivity)

open ProbabilityTheory in
theorem mass (hz : 0 < z.im) : (∫ x, ‖kernel 0 z x‖) = π / z.im := by
  let y : ℝ≥0 := ⟨z.im, hz.le⟩
  have h := integral_cauchyPDFReal_eq_one z.re (show y ≠ 0 from (show 0 < y from hz).ne')
  simp_rw [cauchyPDFReal_def, integral_const_mul] at h
  have e (x) : ‖kernel 0 z x‖ = ((x - z.re) ^ 2 + z.im ^ 2)⁻¹ := by
    rw [kernel, norm_inv, norm_pow, zero_add, ← normSq_eq_norm_sq, normSq_apply]
    simp [sq]
  simp_rw [e]
  field_simp at h ⊢
  exact h

theorem int_abs (hz : 0 < z.im) : Integrable (fun x => ‖kernel 0 z x‖) := by
  by_contra e
  have := mass hz
  rw [integral_undef e] at this
  exact (div_pos Real.pi_pos hz).ne this

theorem integrable_kernel (hz : 0 < z.im) : Integrable (kernel m z) :=
  ((int_abs hz).const_mul _).mono' (continuous_kernel hz).aestronglyMeasurable
    (.of_forall (bound hz m))

variable (f : ℝ →ᵇ ℂ)

private theorem int_mul {g} (hg : Integrable g) : Integrable (fun x => f x * g x) :=
  hg.bdd_mul f.continuous.aestronglyMeasurable (.of_forall f.norm_coe_le_norm)

theorem integrable (hz : 0 < z.im) : Integrable (fun x => f x * kernel m z x) :=
  int_mul _ (integrable_kernel hz)

theorem transform_le (hz : 0 < z.im) :
    ‖transform m f z‖ ≤ ‖f‖ * π / z.im ^ (m + 1) := by
  have h (x) : ‖f x * kernel m z x‖ ≤ ‖f‖ * ((z.im ^ m)⁻¹ * ‖kernel 0 z x‖) := by
    rw [norm_mul]
    exact mul_le_mul (f.norm_coe_le_norm _) (bound hz _ _) (norm_nonneg _) (norm_nonneg _)
  refine (norm_integral_le_of_norm_le
    (((int_abs hz).const_mul _).const_mul _) (.of_forall h)).trans ?_
  rw [integral_const_mul, integral_const_mul, mass hz, pow_succ]
  exact le_of_eq (by ring)

theorem limit {α : Type*} {l : Filter α} {v : α → ℂ}
    (hv : Tendsto (fun x => (v x).im) l atTop) :
    Tendsto (fun x => transform m f (v x)) l (𝓝 0) :=
  squeeze_zero_norm' ((hv.eventually (eventually_gt_atTop 0)).mono fun _ => transform_le f)
    (((tendsto_pow_atTop (Nat.succ_ne_zero m)).comp hv).const_div_atTop _)

open Metric

private theorem local_bound (hz : 0 < z.im) (hw : dist w z < z.im / 2) (x : ℝ) :
    ‖kernel m w x‖ ≤ 2 ^ (m + 2) * ‖kernel m z x‖ := by
  have zpos : 0 < ‖x - z‖ := norm_pos_iff.mpr (nonzero hz x)
  have h : ‖x - z‖/2 ≤ ‖x - w‖ := by
    rw [dist_eq_norm] at hw
    have d := dist_triangle (x : ℂ) w z
    simp only [dist_eq_norm] at d
    linarith [lower z x]
  rw [kernel, kernel, norm_inv, norm_inv, norm_pow, norm_pow]
  exact (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) h (m + 2))).trans
    (by rw [div_pow, inv_div, div_eq_mul_inv])

private theorem param (hz : 0 < z.im) {g : ℂ → ℝ → ℂ}
    (hg : ∀ w, 0 < w.im → Integrable (g w)) (a : ℂ)
    (hd : ∀ w, 0 < w.im → ∀ x, HasDerivAt (fun t => g t x) (a * kernel m w x) w) :
    HasDerivAt (fun t => ∫ x, f x * g t x) (a * transform m f z) z := by
  have h := continuous_im.continuousAt.eventually (lt_mem_nhds hz)

  have s := inter_mem h (ball_mem_nhds z (half_pos hz))
  rw [transform, ← integral_const_mul]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun w x => a * (f x * kernel m w x))
    s (h.mono fun w hw => (int_mul f (hg w hw)).aestronglyMeasurable)
    (int_mul f (hg z hz)) ((integrable f hz).const_mul a).aestronglyMeasurable
    ?_
    ((((integrable_kernel (m := m) hz).norm.const_mul (2 ^ (m + 2))).const_mul ‖f‖).const_mul ‖a‖)
    ?_).2
  · refine .of_forall fun x w hw => ?_
    rw [norm_mul, norm_mul]
    gcongr
    · exact f.norm_coe_le_norm _
    · exact local_bound hz hw.2 x
  · exact .of_forall fun x w hw => by
      rw [mul_left_comm]
      exact (hd w hw.1 x).const_mul _

theorem deriv (hz : 0 < z.im) :
    HasDerivAt (transform m f) ((m + 2 : ℂ) * transform (m + 1) f z) z := by
  refine param _ hz (fun _ hw => integrable_kernel hw) _ (fun w hw x => ?_)
  have h := nonzero hw x
  convert! (((hasDerivAt_id' w).const_sub (x : ℂ)).fun_inv h).fun_pow (m + 2) using 1
  · simp only [kernel, inv_pow]
  · push_cast
    rw [kernel]
    rw [pow_add _ (m + 1), inv_pow, mul_inv, neg_neg, one_div, mul_assoc]

private theorem const {g : ℂ → ℂ} (hg : ∀ z, 0 < z.im → HasDerivAt g 0 z)
    (hz : 0 < z.im) (hw : 0 < w.im) : g z = g w :=
  (isOpen_lt continuous_const continuous_im).is_const_of_deriv_eq_zero
    (convex_halfSpace_im_gt 0).isPreconnected
    (fun z hz => (hg z hz).differentiableAt.differentiableWithinAt)
    (fun _ hz => (hg _ hz).deriv) hz hw

private theorem zero (h : ∀ z, 0 < z.im → HasDerivAt (transform m f) 0 z)
    (hz : 0 < z.im) : transform m f z = 0 := by
  have e : Tendsto (fun y : ℝ => (⟨0, y⟩:ℂ).im) atTop atTop := tendsto_id
  exact tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds (limit f e)
    ((eventually_gt_atTop 0).mono fun y => const (w := ⟨0, y⟩) h hz)

theorem integral_kernel (hz : 0 < z.im) : (∫ x, kernel m z x) = 0 := by
  suffices transform m (1 : ℝ →ᵇ ℂ) z = 0 by simpa [transform] using this
  refine zero _ (fun w hw => ?_) hz
  have d := deriv (m := m) 1 hw
  have a : HasDerivAt (fun x : ℝ => w + x) 1 0 := ofRealCLM.hasDerivAt.const_add _
  have b := d.comp_of_eq 0 a (by simp)

  have c : transform m (1 : ℝ →ᵇ ℂ) ∘ (fun x : ℝ => w + x) =
      fun _ => transform m (1 : ℝ →ᵇ ℂ) w := by
    funext x
    rw [Function.comp_apply, transform, transform, ← integral_add_right_eq_self _ x]
    simp [kernel]
  rw [c, mul_one] at b
  exact d.congr_deriv (b.unique (hasDerivAt_const ..))

/-! ## Detection -/

private theorem descend (h : ∀ z, 0 < z.im → transform m f z = 0) :
    ∀ z, 0 < z.im → transform 0 f z = 0 := by
  induction m with
  | zero => exact h
  | succ m ih =>
    exact ih fun _ => zero f fun z hz => (deriv f hz).congr_deriv (by rw [h z hz, mul_zero])

private def gap (w z : ℂ) (x : ℝ) : ℂ := (x - z)⁻¹ - conj ((x - w)⁻¹)

private def jump (f : ℝ →ᵇ ℂ) (w z : ℂ) : ℂ := ∫ x, f x * gap w z x

private theorem jump_star : jump f w z = -conj (jump (star f) z w) := by
  unfold jump
  rw [← integral_conj, ← integral_neg]
  simp [gap, ← mul_neg]

private theorem gap_mul (hw : 0 < w.im) (hz : 0 < z.im) (x : ℝ) :
    gap w z x = (z - conj w) * ((x - z)⁻¹ * conj ((x - w)⁻¹)) := by
  have h := nonzero hz x
  have h' : x - conj w ≠ 0 := by simpa using ((map_ne_zero conj).mpr (nonzero hw x))
  simp [gap]
  field_simp
  abel

private theorem L2 (hz : 0 < z.im) : MemLp (fun x : ℝ => (x - z)⁻¹) 2 := by
  rw [memLp_two_iff_integrable_sq_norm (by fun_prop)]
  simpa [kernel] using int_abs hz

private theorem gap_int (hw : 0 < w.im) (hz : 0 < z.im) : Integrable (gap w z) := by
  rw [funext (gap_mul hw hz)]
  exact ((L2 hz).integrable_mul (L2 hw).star).const_mul _

private theorem jump_deriv (hw : 0 < w.im) (hz : 0 < z.im) :
    HasDerivAt (jump f w) (transform 0 f z) z := by
  rw [← one_mul (transform ..)]
  refine param _ hz (fun _ => gap_int hw) _ (fun t ht x => ?_)
  apply HasDerivAt.sub_const
  exact (((hasDerivAt_id' t).const_sub (x : ℂ)).fun_inv (nonzero ht x)).congr_deriv
    (by simp [kernel])

theorem integral_affine {a : ℝ} (ha : 0 < a) (b : ℝ) (g : ℝ → ℂ) :
    (∫ x, g x) = a * ∫ x, g (a * x + b) := by
  rw [Measure.integral_comp_mul_left (fun t => g (t + b)), integral_add_right_eq_self,
      abs_of_pos (inv_pos.mpr ha), real_smul, ofReal_inv, mul_inv_cancel_left₀]
  exact ofReal_ne_zero.mpr ha.ne'

private theorem above : 0 < I.im := by simp

private theorem gap_mass : (∫ x, gap I I x) ≠ 0 := by
  have h (x) : gap I I x = (2 * I) * ‖kernel 0 I x‖ := by
    rw [gap_mul above above, sub_conj, mul_conj, normSq_eq_norm_sq]
    simp [kernel]
  simp_rw [h, integral_const_mul, integral_complex_ofReal, mass above, I_im, div_one]
  exact mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) (ofReal_ne_zero.mpr Real.pi_pos.ne')

private theorem scale (t : ℝ) {y : ℝ} (hy : 0 < y) :
    jump f ⟨t, y⟩ ⟨t, y⟩ = ∫ x, f (y * x + t) * gap I I x := by
  rw [jump, integral_affine hy t, ← integral_const_mul]
  congr 1
  funext x
  rw [mul_left_comm]
  congr 1
  have h : ((y * x + t : ℝ) : ℂ) - ⟨t, y⟩ = y * (x - I) := by apply Complex.ext <;> simp
  simp only [gap, h, mul_inv, map_mul, map_inv₀, conj_ofReal]
  rw [← mul_sub, mul_inv_cancel_left₀ (ofReal_ne_zero.mpr hy.ne')]

private theorem jump_edge (t : ℝ) : Tendsto (fun y => jump f ⟨t, y⟩ ⟨t, y⟩)
    (𝓝[>] 0) (𝓝 (f t * ∫ x, gap I I x)) := by
  rw [← integral_const_mul]
  refine Tendsto.congr' ((eventually_mem_nhdsWithin).mono fun _ hy => (scale f t hy).symm) ?_

  have h := gap_int above above
  refine tendsto_integral_filter_of_dominated_convergence _ (.of_forall fun y =>
    AEStronglyMeasurable.mul (by fun_prop) h.1)
    ?_ (h.norm.const_mul ‖f‖) (.of_forall fun x => ?_)
  · exact .of_forall fun y => .of_forall fun x => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm _) (norm_nonneg _)
  · simpa using ((show Continuous (fun y => f (y * x + t) * gap I I x)
      from by fun_prop).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))

/-- Both families of transforms vanish only on constants. -/
theorem detect (h : ∀ z, 0 < z.im → transform m f z = 0)
    (hs : ∀ z, 0 < z.im → transform m (star f) z = 0) (x y : ℝ) : f x = f y := by
  refine mul_right_cancel₀ gap_mass (tendsto_nhds_unique_of_eventuallyEq (jump_edge f x)
    (jump_edge f y) (eventually_mem_nhdsWithin.mono fun t ht => ?_))
  have hx : 0 < (⟨x, t⟩:ℂ).im := ht
  have hy : 0 < (⟨y, t⟩:ℂ).im := ht
  dsimp only
  rw [const (fun z hz => (jump_deriv f hx hz).congr_deriv (descend f h z hz)) hx hy,
      jump_star f, jump_star f (w := ⟨y, t⟩),
      const (fun z hz => (jump_deriv (star f) hy hz).congr_deriv (descend _ hs z hz)) hx hy]

/-! ## Change of variables -/

theorem transform_add (g : ℝ →ᵇ ℂ) (hz : 0 < z.im) :
    transform m (f + g : ℝ → ℂ) z = transform m f z + transform m g z := by
  simp_rw [transform, Pi.add_apply, add_mul]
  exact integral_add (integrable _ hz) (integrable _ hz)

theorem transform_smul (f : ℝ → ℂ) (r : ℂ) :
    transform m (r • f) z = r • transform m f z := by
  simp_rw [transform, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]

theorem affine {f g : ℝ → ℂ} {a : ℝ} (ha : 0 < a) (b : ℝ) (r : ℂ)
    (h : ∀ x, g (a * x + b) = r * f x) :
    transform m g (a * z + b) = a * (r / (a : ℂ) ^ (m + 2)) * transform m f z := by
  rw [transform, integral_affine ha b, mul_assoc (a : ℂ), transform]
  congr 1
  rw [← integral_const_mul]
  congr 1
  funext x
  rw [h, kernel, kernel, ofReal_add, ofReal_mul, add_sub_add_right_eq_sub,
      ← mul_sub, mul_pow, mul_inv, div_eq_mul_inv]
  exact mul_mul_mul_comm ..

/-- Correction term harmless for the transform. -/
def Null (m : ℕ) (p : ℝ → ℂ) : Prop :=
  ∀ z, 0 < z.im → Integrable (fun x => p x * kernel m z x) ∧ transform m p z = 0

namespace Null

variable {p : ℝ → ℂ}

theorem mul_const (h : Null m p) (r : ℂ) : Null m (fun x => p x * r) := by
  intro z hz
  simp only [mul_comm (p _) r, transform, mul_assoc, integral_const_mul]

  exact ⟨(h z hz).1.const_mul _, mul_eq_zero_of_right _ (h z hz).2⟩

theorem sum {ι : Type*} [Fintype ι] {p : ι → ℝ → ℂ} (hp : ∀ i, Null m (p i)) :
    Null m (fun x => ∑ i, p i x) := by
  intro z hz
  simp only [transform, Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => (hp i z hz).1)]
  exact ⟨integrable_finsetSum _ (fun i _ => (hp i z hz).1),
    Finset.sum_eq_zero (fun i _ => (hp i z hz).2)⟩

theorem power {k : ℕ} (hk : k ≤ m) : Null m (fun x => (x : ℂ) ^ k) := by
  induction k generalizing m with
  | zero =>
    intro z hz
    simp only [transform, pow_zero, one_mul]
    exact ⟨integrable_kernel hz, integral_kernel hz⟩
  | succ k ih =>
    obtain _|m := m
    · omega
    intro z hz
    obtain ⟨a, b⟩ := ih (Nat.le_of_succ_le_succ hk) z hz
    obtain ⟨c, d⟩ := ih (m := m + 1) (by omega) z hz
    have e (x : ℝ) : (x : ℂ) ^ (k + 1) * kernel (m + 1) z x =
        (x : ℂ) ^ k * kernel m z x + z * ((x : ℂ) ^ k * kernel (m + 1) z x) := by
      have := nonzero hz x
      unfold kernel
      field_simp
      ring

    simp only [transform, e]
    exact ⟨a.add (c.const_mul z), by
      rw [integral_add a (c.const_mul z), integral_const_mul]
      exact (congrArg₂ (·+·) b (mul_eq_zero_of_right z d)).trans (add_zero _)⟩

theorem neg_power {k : ℕ} (hk : k ≤ m) : Null m (fun x => (-(x : ℂ)) ^ k) := by
  simpa [← mul_pow] using (power hk).mul_const ((-1) ^ k)

end Null

private theorem ae_nonzero : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by simp [ae_iff]

theorem integral_swap (g : ℝ → ℂ) :
    (∫ x, g x) = ∫ x : ℝ, ((x : ℂ) ^ 2)⁻¹ * g (-x⁻¹) := by
  have e : (fun x : ℝ => -x⁻¹) '' {0}ᶜ = {0}ᶜ := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      simpa using hx
    · exact fun x hx => ⟨-x⁻¹, by simpa using hx, by simp⟩
  have h (x : ℝ) (hx : x ∈ ({0}ᶜ : Set ℝ)) :
      HasDerivWithinAt (fun x => -x⁻¹) ((x ^ 2)⁻¹) {0}ᶜ x :=
    by simpa [neg_div] using! (((hasDerivAt_id' x).fun_inv hx).neg.hasDerivWithinAt (s := {0}ᶜ))
  have r := integral_image_eq_integral_abs_deriv_smul (measurableSet_singleton _).compl h
    (neg_injective.comp inv_injective).injOn g
  have t : volume.restrict {(0 : ℝ)}ᶜ = volume := Measure.restrict_eq_self_of_ae_mem ae_nonzero

  rw [e, t] at r
  simpa [real_smul] using r

theorem swap (g : ℝ →ᵇ ℂ) {p : ℝ → ℂ} (hp : Null m p)
    (hs : ∀ x : ℝ, x ≠ 0 → g x = (x : ℂ) ^ m * f (-x⁻¹) + p x)
    (hz : 0 < z.im) (hw : 0 < w.im) (e : w = -z⁻¹) :
    transform m g w = (-z) ^ (m + 2) * transform m f z := by
  rw [← sub_zero (transform ..), ← (hp w hw).2, transform, transform,
      ← integral_sub (integrable g hw) (hp w hw).1, transform,
      integral_swap (fun x => f x * _), ← integral_const_mul]
  refine integral_congr_ae (ae_nonzero.mono fun x hx => ?_)
  have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx
  have hz' : z ≠ 0 := by rintro rfl; simp at hz
  have d : ((-x⁻¹ : ℝ) : ℂ) - z = (-z) * ((x - w) / x) := by
    rw [e, ofReal_neg, ofReal_inv]
    field_simp
    ring
  dsimp only
  rw [← sub_mul, hs x hx, add_sub_cancel_right, kernel, kernel, d, mul_pow, div_pow]
  have := nonzero hw x
  field_simp [neg_ne_zero.mpr hz']
  ring

end OAI.NumberTheory.Transcendence.BoundaryCauchy
