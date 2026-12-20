module

public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import OAI.NumberTheory.RankCircuits.LT.Arch.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Abel inversion on profiles

Writing `shell F` for the parabolic integral on radial profiles, we show
it surjective for both F=ℝ and F=ℂ. Indeed `shell ℂ` is essentially
taking an antiderivative, and `shell ℝ` composed twice gives `shell ℂ`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate
open XL.Auto GL2

namespace Arch

namespace Profile

variable (p : Profile)

lemma continuous : Continuous p := p.smooth.continuous

def diff : Profile where
  val := deriv p
  smooth := (contDiff_infty_iff_deriv.mp p.smooth).2
  tail := by
    obtain ⟨x, hx⟩ := eventually_atTop.1 p.tail
    filter_upwards [eventually_gt_atTop x] with t ht
    have h : p.val =ᶠ[𝓝 t] fun _ ↦ 0 :=
      (eventually_ge_nhds ht).mono fun y hy ↦ hx y hy
    rw [h.deriv.eq_of_nhds]
    simp

lemma hasDerivAt (x : ℝ) : HasDerivAt p (p.diff x) x :=
  (p.smooth.differentiable (by simp) x).hasDerivAt

def scale (a : ℝ) : Profile where
  val x := a * p x
  smooth := contDiff_const.mul p.smooth
  tail := p.tail.mono <| by intro x hx; simp [hx]

section shell

variable (𝕜 : Type*) [NormedAddCommGroup 𝕜]

lemma support_radial_bounded (a : ℝ) : ∃ r, ∀ x, a ≤ x → ∀ u : 𝕜,
    p (x + ‖u‖ ^ 2) ≠ 0 → u ∈ Metric.closedBall 0 r := by
  obtain ⟨b, hb⟩ := eventually_atTop.1 p.tail
  refine ⟨b + 1 - a, fun x hx u h ↦ ?_⟩
  have : x + ‖u‖ ^ 2 < b := lt_of_not_ge (fun he ↦ h (hb _ he))
  rw [Metric.mem_closedBall, dist_zero_right]
  nlinarith [sq_nonneg (‖u‖-1)]

lemma radial_compact [ProperSpace 𝕜] (x : ℝ) :
    HasCompactSupport fun u : 𝕜 ↦ p (x + ‖u‖ ^ 2) := by
  obtain ⟨r, hr⟩ := p.support_radial_bounded 𝕜 x
  exact .of_support_subset_isCompact (isCompact_closedBall 0 r) (fun u ↦ hr x le_rfl u)

variable [MeasureSpace 𝕜]

lemma shell_scale (a x : ℝ) :
    shell 𝕜 (p.scale a) x = a * shell 𝕜 p x :=
  integral_const_mul _ _

variable [ProperSpace 𝕜] [BorelSpace 𝕜] [IsFiniteMeasureOnCompacts (volume (α := 𝕜))]

lemma radial_integrable (x : ℝ) :
    Integrable fun u : 𝕜 ↦ p (x + ‖u‖ ^ 2) :=
  (p.continuous.comp' (by fun_prop)).integrable_of_hasCompactSupport (p.radial_compact _ x)

private lemma hasDerivAt_shell (x : ℝ) :
    HasDerivAt (shell 𝕜 p) (shell 𝕜 p.diff x) x := by
  obtain ⟨r, hr⟩ := p.diff.support_radial_bounded 𝕜 (x-1)
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := x-1) (b := x+1) |>.prod
      (isCompact_closedBall (0:𝕜) r)).exists_bound_of_continuousOn
      (f := fun z ↦ p.diff (z.1 + ‖z.2‖ ^ 2)) (p.diff.continuous.comp' (by fun_prop) |>.continuousOn)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun y u ↦ p (y + ‖u‖ ^ 2)) (F' := fun y u ↦ p.diff (y + ‖u‖ ^ 2))
      (s := Icc (x-1) (x+1))
      (bound := (Metric.closedBall (0:𝕜) r).indicator (fun _ ↦ C))
      (Icc_mem_nhds (by linarith) (by linarith))
      (.of_forall fun y ↦ (p.radial_integrable _ y).aestronglyMeasurable)
      (p.radial_integrable _ x)
      (p.diff.radial_integrable _ x).aestronglyMeasurable
      (.of_forall fun u y hy ↦ ?_) ?_
      (.of_forall fun u y _ ↦ ?_)).2
  · by_cases hu : u ∈ Metric.closedBall 0 r
    · rw [indicator_of_mem hu]
      exact hC (y,u) ⟨hy,hu⟩
    · rw [indicator_of_notMem hu, not_ne_iff.mp (mt (hr y hy.1 u) hu), norm_zero]
  · rw [integrable_indicator_iff measurableSet_closedBall]
    exact integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne
  · simpa [Function.comp_def] using! (p.hasDerivAt _).comp y ((hasDerivAt_id' y).add_const (‖u‖ ^ 2))

def wrap : Profile where
  val := shell 𝕜 p
  smooth := by
    rw [contDiff_infty]
    intro n
    induction n generalizing p with
    | zero =>
      rw [Nat.cast_zero, contDiff_zero]
      exact continuous_iff_continuousAt.mpr (fun x ↦ (p.hasDerivAt_shell _ x).continuousAt)
    | succ n ih =>
      rw [Nat.cast_succ, contDiff_succ_iff_deriv]
      refine ⟨fun x ↦ (p.hasDerivAt_shell _ x).differentiableAt, by simp, ?_⟩
      rw [show deriv (shell 𝕜 p) = shell 𝕜 p.diff from
        funext (fun x ↦ (p.hasDerivAt_shell _ x).deriv)]
      exact ih p.diff
  tail := by
    obtain ⟨a,h⟩ := eventually_atTop.1 p.tail
    filter_upwards [eventually_ge_atTop a] with x hx
    unfold shell
    rw [show (fun u : 𝕜 ↦ p (x+‖u‖^2)) = (fun _ ↦ 0) by
      exact funext fun u ↦ h _ (le_add_of_le_of_nonneg hx (sq_nonneg _))]
    exact integral_zero _ _

lemma wrap_apply (x : ℝ) : p.wrap 𝕜 x = shell 𝕜 p x := rfl

end shell

lemma shell_complex_diff (x : ℝ) : shell ℂ p.diff x =
    -volume.real (Metric.ball (0:ℂ) 1) * p x := by
  let g := fun t : ℝ ↦ p (x+t^2)
  have gc : HasCompactSupport g := by simpa [g] using p.radial_compact ℝ x
  have gs : ContDiff ℝ 1 g := (p.smooth.of_le (by simp)).comp (f := fun t : ℝ ↦ x+t^2) (by fun_prop)
  have gd : deriv g = fun t ↦ 2 * (t * p.diff (x+t^2)) := by
    funext t
    convert! ((p.hasDerivAt _).comp t (((hasDerivAt_id' t).pow 2).const_add x)).deriv using 1
    simp
    ring
  have I := gc.integral_Ioi_deriv_eq gs 0
  rw [gd, integral_const_mul, show g 0 = p x by simp [g]] at I
  rw [shell, integral_fun_norm_addHaar volume (fun t ↦ p.diff (x+t^2)),
    Complex.finrank_real_complex]
  simp only [show 2-1=1 from rfl, pow_one, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  linear_combination (volume.real (Metric.ball (0:ℂ) 1)) * I

lemma shell_real_twice (x : ℝ) : shell ℝ (p.wrap ℝ) x = shell ℂ p x := by
  let F := fun z : ℝ × ℝ ↦ p (x + ‖z.1‖^2 + ‖z.2‖^2)
  have h : F ∘ Complex.measurableEquivRealProd = fun z ↦ p (x + ‖z‖^2) := by
    funext z
    change p (x + ‖z.re‖^2 + ‖z.im‖^2) = _
    simp [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, add_assoc]
  have m := Complex.volume_preserving_equiv_real_prod
  have hi : Integrable F := by
    rw [← m.integrable_comp_emb (by exact MeasurableEquiv.measurableEmbedding _), h]
    exact p.radial_integrable _ _
  rw [shell, shell, ← h]
  simp only [Function.comp_def]
  rw [m.integral_comp (by exact MeasurableEquiv.measurableEmbedding _), Measure.volume_eq_prod,
    integral_prod _ hi]
  rfl

lemma exists_shell_complex : ∃ q : Profile, ∀ x, shell ℂ q x = p x := by
  have h : 0 < volume.real (Metric.ball (0:ℂ) 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume _ (by norm_num)).ne'
      measure_ball_lt_top.ne
  refine ⟨p.diff.scale (-volume.real (Metric.ball (0:ℂ) 1))⁻¹, fun x ↦ ?_⟩
  rw [shell_scale, shell_complex_diff, inv_mul_cancel_left₀ (neg_ne_zero.mpr h.ne')]

lemma exists_shell_real : ∃ q : Profile, ∀ x, shell ℝ q x = p x := by
  obtain ⟨q, h⟩ := p.exists_shell_complex
  exact ⟨q.wrap ℝ, fun x ↦ by rw [shell_real_twice, h]⟩

lemma shell_pos (𝕜 : Type*) [RCLike 𝕜] [MeasureSpace 𝕜] [BorelSpace 𝕜]
    [IsFiniteMeasureOnCompacts (volume (α := 𝕜))] [Measure.IsOpenPosMeasure (volume (α := 𝕜))]
    (hp : 0 ≤ p.val) (x y : ℝ) (hxy : x ≤ y) (hy : 0 < p y) :
    0 < shell 𝕜 p x := by
  refine integral_pos_of_integrable_nonneg_nonzero
    (p.continuous.comp' (by fun_prop))
    (p.radial_integrable _ _) (fun _ ↦ hp _) (x := (Real.sqrt (y-x) : 𝕜)) ?_
  simpa [Real.sq_sqrt (sub_nonneg.mpr hxy)] using hy.ne'

def times (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) : Profile where
  val x := p x * f x
  smooth := p.smooth.mul hf
  tail := p.tail.mono <| by intro x hx; simp [hx]

def comp (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hf' : Tendsto f atTop atTop) : Profile where
  val x := p (f x)
  smooth := p.smooth.comp hf
  tail := hf'.eventually p.tail

end Profile

end Arch
end OAI.NumberTheory.RankCircuits.LT
