module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Optics.Horizon
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.DiscreteSubset
import Mathlib.Analysis.Analytic.Order

/-!
# Local meromorphic structure of the spectral transform
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

open MeasureTheory Set Function Filter Topology
open Complex
open scoped Classical Real ENNReal NNReal ContDiff ComplexConjugate

namespace Optics

open Analysis.Langlands

open ArithmeticIntersections

variable {S : Set Nat.Primes}


lemma rim_analytic (z) : AnalyticAt ℂ (laplace rim) z :=
  (differentiable_laplace_of_compact rim_smooth.continuous rim_compact).analyticAt _

lemma kernel_analytic {z : ℂ} (hz : z ≠ 0) : AnalyticAt ℂ kernel z :=
  (AnalyticAt.comp (g := laplace rim) (f := Neg.neg) (rim_analytic (-z))
    analyticAt_id.neg).div analyticAt_id hz

lemma kernel_meas : Measurable kernel := by
  have c : Continuous (laplace rim) :=
    continuous_iff_continuousAt.mpr fun z => (rim_analytic z).continuousAt
  unfold kernel; fun_prop

lemma kernel_bound (B : ℝ) (hB : 0 < B) {d : ℝ} (hd : 0 < d) :
    ∃ C : ℝ, ∀ (z : ℂ), ‖z‖ ≤ B → ∀ t : ℝ, d ≤ ‖z-I*t‖ →
      ‖kernel (z-I*t)‖ ≤ C * (1+t^2)⁻¹ := by
  obtain ⟨A,hA⟩ := laplace_decay_of_compact (n := 2) (rim_smooth.of_le (by decide))
    rim_compact (-B) B
  refine ⟨(1+B)^2 * A / d,fun z hz t h => ?_⟩
  let v := z - I*t
  have e : (-v).re ∈ Icc (-B) B := by
    have g := abs_le.mp ((abs_re_le_norm z).trans hz)
    simp [v]; exact ⟨by linarith,by linarith⟩
  have h1 : |t| ≤ B + ‖v‖ := by
    have m := norm_sub_le z v
    rw [show z-v = I*t by unfold v; ring] at m
    exact (show |t| ≤ _ by simpa using m).trans (by linarith)
  have h2 : 1+t^2 ≤ (1+B)^2 * (1+‖-v‖)^2 := by
    calc
      _ ≤ (1+|t|)^2 := by nlinarith [sq_abs t, abs_nonneg t]
      _ ≤ _ := by
        rw [← mul_pow,norm_neg]
        apply pow_le_pow_left₀ (by positivity)
        nlinarith [norm_nonneg v]
  rw [kernel,norm_div, ← div_eq_mul_inv,le_div_iff₀ (by positivity),
    div_mul_eq_mul_div]
  apply div_le_div₀ _ _ hd h
  · have : 0 ≤ A := le_trans (by positivity) (hA _ e)
    positivity
  · change ‖laplace rim (-v)‖ * _ ≤ _
    rw [mul_comm]
    calc
      _ ≤ ((1+B)^2 * (1+‖-v‖)^2) * ‖laplace rim (-v)‖ := by gcongr
      _ ≤ _ := by rw [mul_assoc]; gcongr; exact hA _ e

def glint (μ : Measure ℝ) (z : ℂ) := ∫ t, kernel (z-I*t) ∂μ

variable {μ : Measure ℝ} {z : ℂ}

lemma kernel_pole :
    ∃ H, AnalyticAt ℂ H 0 ∧ ∀ z : ℂ, z ≠ 0 → kernel z = 1 / z + H z := by
  have h : AnalyticAt ℂ (fun z => laplace rim (-z)) 0 :=
    AnalyticAt.comp (f := Neg.neg) (g := laplace rim) (rim_analytic _) analyticAt_id.neg
  obtain ⟨H,ha,e⟩ := h.exists_eq_sum_add_pow_mul 1
  simp [rim_one, -laplace_zero] at e
  exact ⟨H,ha,fun z hz => by rw [kernel,e,add_div,mul_div_cancel_left₀ _ hz]⟩

def Tail (μ : Measure ℝ) := Integrable (fun t => (1+t^2)⁻¹) μ

lemma glint_clear (ht : Tail μ) {r : ℝ} (rpos : 0 < r)
    (gap : ∀ᵐ t : ℝ ∂μ, r ≤ ‖z-I*t‖) :
    AnalyticAt ℂ (glint μ) z ∧ ∀ᶠ w in 𝓝 z, Integrable (fun t : ℝ => kernel (w-I*t)) μ := by
  let U := Metric.ball z (r/2)
  obtain ⟨C,hC⟩ := kernel_bound (‖z‖+r) (by positivity) (half_pos rpos)
  have k (v) (hv : v ∈ U) := analytic_integral (z := v) (U := U)
    (F := fun w (t : ℝ) => kernel (w-I*t)) (Metric.isOpen_ball.mem_nhds hv)
    (fun _ => (kernel_meas.comp (by fun_prop)).aestronglyMeasurable)
    ((show Integrable _ μ from ht).const_mul C)
    (by
      filter_upwards [gap] with t g w hw
      have a : ‖w-z‖ < r/2 := by rwa [← dist_eq_norm]
      have gg : r/2 ≤ ‖w-I*t‖ := by
        have i := norm_sub_le (w-I*t) (w-z)
        rw [show w-I*t-(w-z) = z-I*t by ring] at i
        linarith
      have b : ‖w‖ ≤ ‖z‖ + r := by linarith [norm_le_norm_sub_add w z]
      exact ⟨(kernel_analytic (norm_pos_iff.mp ((half_pos rpos).trans_le gg))).differentiableAt.comp w
        (f := fun x => x - I*t) (by fun_prop),hC _ b _ gg⟩)
  have u : z ∈ U := Metric.mem_ball_self (half_pos rpos)
  exact ⟨(k z u).2,Eventually.mono (Metric.isOpen_ball.mem_nhds u) fun _ h => (k _ h).1⟩

lemma glint_off (ht : Tail μ) (hz : z.re ≠ 0) :
    AnalyticAt ℂ (glint μ) z ∧ Integrable (fun t : ℝ => kernel (z-I*t)) μ := by
  have h := glint_clear ht (z := z) (abs_pos.mpr hz)
    (ae_of_all _ fun t => by simpa using abs_re_le_norm (z-I*t))
  exact ⟨h.1,h.2.self_of_nhds⟩

def Single (F : ℂ → ℂ) (z c : ℂ) :=
  ∃ H, AnalyticAt ℂ H z ∧ ∀ᶠ w in 𝓝 z, (w ≠ z ∨ c = 0) → F w = c / (w-z) + H w

def residue (μ : Measure ℝ) (z : ℂ) : ℂ :=
  if z.re = 0 then (μ.real {z.im} : ℂ) else 0

lemma glint_single (ht : Tail μ) [IsLocallyFiniteMeasure μ]
    (hd : IsDiscrete μ.support) (z : ℂ) :
    Single (glint μ) z (residue μ z) := by
  by_cases hz : z.re ≠ 0
  · rw [residue,ite_eq_right hz]
    exact ⟨_,(glint_off ht hz).1,Eventually.of_forall (by simp)⟩
  replace hz := not_not.mp hz
  rw [residue,ite_eq_left hz]
  have zi : I * z.im = z := by apply Complex.ext <;> simp [hz]
  let ν := μ.restrict {z.im}ᶜ
  have away : IsClosed (μ.support \ {z.im}) :=
    isClosed_of_subset_discrete_closed sdiff_subset hd Measure.isClosed_support
  obtain ⟨r,rpos,g⟩ := Metric.mem_nhds_iff.mp
    (away.isOpen_compl.mem_nhds (x := z.im) (by simp))
  have tn : Tail ν := (show Integrable _ μ from ht).restrict
  obtain ⟨a,b⟩ := glint_clear tn (z := z) rpos (by
    unfold ν
    rw [ae_restrict_iff' (measurableSet_singleton _).compl]
    filter_upwards [Measure.support_mem_ae] with t h hn
    have hr : r ≤ |z.im - t| := by
      by_contra! hh
      exact g (show t ∈ Metric.ball z.im r by rwa [Metric.mem_ball,dist_comm,Real.dist_eq])
        ⟨h,hn⟩
    exact hr.trans (by simpa using abs_im_le_norm (z-I*t)))
  obtain ⟨H,ha,e⟩ := kernel_pole
  have c : AnalyticAt ℂ (fun w => H (w-z)) z :=
    AnalyticAt.comp (f := fun w => w-z) (g := H) (by simpa)
      (analyticAt_id.sub analyticAt_const)
  refine ⟨fun w => μ.real {z.im} * H (w-z) + glint ν w, (analyticAt_const.mul c).add a, ?_⟩
  filter_upwards [b] with w hw
  have ge : glint μ w =
      μ.real {z.im} * kernel (w-z) + glint ν w := by
    unfold glint
    conv_lhs => rw [← Measure.restrict_add_restrict_compl (μ := μ) (measurableSet_singleton z.im)]
    have hi : Integrable (fun t : ℝ => kernel (w-I*t)) (μ.restrict {z.im}) :=
      integrableOn_singleton (μ := μ) (x := z.im) (hx := isCompact_singleton.measure_lt_top)
    rw [integral_add_measure hi hw,integral_singleton,zi,Complex.real_smul]
  rw [ge]
  rintro (hne|h)
  · rw [e _ (sub_ne_zero.mpr hne)]
    ring
  · simp [h]

end Optics

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel
