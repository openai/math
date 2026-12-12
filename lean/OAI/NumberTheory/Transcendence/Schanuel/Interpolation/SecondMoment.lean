module

public import OAI.NumberTheory.Transcendence.Schanuel.CAT.Interpolation
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz

/-!
# Averaging the square norm on analytic disks
-/

public section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Interpolation

open Matrix Metric Filter Topology
open scoped Matrix.Norms.Frobenius
open MeasureTheory

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Variance decomposition. -/
theorem second {F : ℂ → H} (hf : DifferentiableOn ℂ F (closedBall 0 1)) :
    (∫ z : Circle, ‖F z‖^2 ∂circleMeasure)
      = ‖F 0‖^2 + ∫ z : Circle, ‖F z - F 0‖^2 ∂circleMeasure := by
  have hc : Continuous (fun z : Circle => F z) :=
    hf.continuousOn.comp_continuous (by fun_prop) (fun z => by simp)
  set f : Circle → H := fun z => F z with hf'
  let := NormedSpace.restrictScalars ℝ ℂ H
  have hav : (∫ z : Circle, F z ∂circleMeasure) = F 0 := by
    erw [← avg_eq_integral_one]
    exact DiffContOnCl.circleAverage (hf.diffContOnCl_ball (by simp))
  change (∫ z, f z ∂circleMeasure) = _ at hav
  change Continuous f at hc
  change (∫ z, ‖f z‖^2 ∂circleMeasure) = ‖F 0‖^2 + ∫ z, ‖f z - F 0‖^2 ∂circleMeasure
  simp_rw [norm_sub_rev _ (F 0), norm_sub_sq (𝕜 := ℂ)]
  rw [integral_add, integral_sub, integral_const_mul, integral_re,
    integral_inner, hav, inner_self_eq_norm_sq]
  · rw [integral_const, probReal_univ, one_smul]
    ring
  all_goals apply Continuous.integrable_of_hasCompactSupport _ (.of_compactSpace _); fun_prop

end

theorem matrix_second {α : Type*} [Fintype α] {F : ℂ → Matrix α α ℂ}
    (hf : DifferentiableOn ℂ F (closedBall 0 1)) :
    (∫ z : Circle, ‖F z‖^2 ∂circleMeasure)
      = ‖F 0‖^2 + ∫ z : Circle, ‖F z - F 0‖^2 ∂circleMeasure := by
  let L : Matrix α α ℂ →ₗᵢ[ℂ] PiLp 2 (fun _ : α => EuclideanSpace ℂ α) := {
    toFun := fun A => .toLp 2 (fun i => .toLp 2 (A i))
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    norm_map' := fun _ => rfl }
  exact second (F := L ∘ F) (L.toContinuousLinearMap.differentiable.comp_differentiableOn hf)

theorem matrix_growth {α : Type*} [Fintype α] {F : ℂ → Matrix α α ℂ}
    (hf : DifferentiableOn ℂ F (closedBall 0 1)) :
    ‖F 0‖^2 + ‖deriv F 0‖^2 ≤ ∫ z : Circle, ‖F z‖^2 ∂circleMeasure := by
  rw [matrix_second hf]
  gcongr
  have idn (z : Circle) : ‖F z - F 0‖ = ‖dslope F 0 z‖ := by
    rw [← sub_smul_dslope, norm_smul]
    simp
  simp_rw [idn]
  rw [matrix_second ((Complex.differentiableOn_dslope
    (closedBall_mem_nhds 0 one_pos)).mpr hf), dslope_same]
  exact le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)

theorem matrix_risk {α : Type*} [Fintype α] {F : ℂ → Matrix α α ℂ} {c : ℝ}
    (hf : DifferentiableOn ℂ F (closedBall 0 1)) (hb : ∀ z : Circle, ‖F z - F 0‖ ≤ c) :
    (∫ z : Circle, ‖F z‖^2 ∂circleMeasure) ≤ ‖F 0‖^2 + c^2 := by
  rw [matrix_second hf]
  gcongr
  have hc : Continuous (fun z : Circle => F z) :=
    hf.continuousOn.comp_continuous (by fun_prop) (fun z => by simp)
  have i := CAT.loop_integrable (((hc.sub (continuous_const (y := F 0))).norm).pow 2)
  simpa using integral_mono i (integrable_const (c^2))
    (fun z => pow_le_pow_left₀ (norm_nonneg _) (hb z) 2)

/-- Disk second moment. -/
theorem orbit_second (z c : ℂ) :
    (∫ w : Circle, ‖z + c * (w : ℂ)‖ ^ 2 ∂circleMeasure) = ‖z‖^2 + ‖c‖^2 := by
  rw [second (F := fun w => z + c * w) (by fun_prop)]
  simp

/-- Locally uniform step bound for bounded analytic disks. -/
theorem small_steps (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (b : ℝ) {r η : ℝ} (hr : 0 < r) (hη : 0 < η) :
    ∀ᶠ δ : ℝ in 𝓝 0, ∀ f : ℂ → E, DifferentiableOn ℂ f (ball 0 r) →
      (∀ z ∈ ball 0 r, ‖f z‖ ≤ b) →
      ∀ z : ℂ, ‖z‖ = δ → ‖f z - f 0‖ ≤ (‖deriv f 0‖ + η) * δ := by
  have double {f : ℂ → E} {c : ℝ} (h : ∀ z ∈ ball 0 r, ‖f z‖ ≤ c) :
      Set.MapsTo f (ball 0 r) (closedBall (f 0) (c+c)) :=
    fun _ hx => mem_closedBall.mpr <| (dist_le_norm_add_norm ..).trans
      (add_le_add (h _ hx) (h _ (mem_ball_self hr)))
  let d := (b+b) / r
  have e : ∀ᶠ δ : ℝ in 𝓝 0, (d + d) / r * δ ≤ η :=
    (show ContinuousAt (fun δ => (d+d)/r*δ) 0 by fun_prop).eventually
      (ge_mem_nhds (by simpa using hη))
  filter_upwards [gt_mem_nhds hr, e] with δ hδ hδ'
  intro f hd hb z hz
  have h₁ : ∀ z ∈ ball 0 r, ‖dslope f 0 z‖ ≤ d := fun _ =>
    Complex.norm_dslope_le_div_of_mapsTo_ball hd (double hb)
  have h₂ := Complex.dist_le_div_mul_dist_of_mapsTo_ball
    ((Complex.differentiableOn_dslope (ball_mem_nhds 0 hr)).mpr hd)
    (double h₁)
    (show z ∈ ball 0 r from mem_ball_zero_iff.mpr (hz.trans_lt hδ))
  rw [dslope_same, dist_zero_right, hz] at h₂
  rw [← sub_smul_dslope, norm_smul, sub_zero, ← hz, mul_comm]
  gcongr
  rw [dist_eq_norm] at h₂
  linarith [norm_sub_norm_le (dslope f 0 z) (deriv f 0)]

end OAI.NumberTheory.Transcendence.Schanuel.Interpolation
