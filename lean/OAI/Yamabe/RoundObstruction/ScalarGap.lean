module

public import OAI.Yamabe.RoundObstruction.EndpointInvariance
public import OAI.Yamabe.Manifolds.Riemannian.Christoffel
public import OAI.Yamabe.Manifolds.Riemannian.MetricDensity
import Mathlib.Tactic.LinearCombination
import OAI.Yamabe.Manifolds.Bundle.GaugeIsomorphisms
import OAI.Yamabe.Manifolds.Bundle.ConfigRegularity
import OAI.Yamabe.Manifolds.Bundle.SpinorNorm
import OAI.Yamabe.Monopole.Background
import OAI.Yamabe.Monopole.GaugeCoercive
import OAI.Yamabe.Monopole.SpinorLaplacian
import OAI.Yamabe.Clutching.ChargeSplitting
import OAI.Yamabe.Manifolds.Bundle.Bundle
import OAI.Yamabe.Manifolds.LaplacianIntegrals
import OAI.Yamabe.Manifolds.Riemannian.ScalarCurvature
import OAI.Yamabe.Manifolds.Density.MetricMeasure

/-!
# Uniform gap for the negative part of scalar curvature

For an ordinary monopole solution with squared spinor norm `V`, the
Weitzenböck identity gives `ΔV/2 = K + RV/4 + |F⁺|²`, where `K ≥ 0`
and `F⁺` consists of the self-dual curvature components. The monopole
equation and the moment map bound imply `|F⁺| ≥ aV` for a fixed `a > 0`.

Completing the square and integrating bounds `(4a)² ∫ |F⁺|²` by the
integral of the squared negative part of scalar curvature. The charge
bounds `∫ |F⁺|²` from below by `24π²`. A nonzero monopole count
gives an ordinary solution for each smooth metric, so the gap is uniform.
-/

namespace OAI

set_option maxSynthPendingDepth 8

noncomputable section
namespace Yamabe.RoundObstruction

open Manifolds Monopole RoundSphere Clutching MeasureTheory
open scoped Yamabe.NormedInstances

venue X (Rn 4)
variable [CompactSpace X] [Boundaryless X]

/-- Completion of squares applied to the heat identity. -/
private theorem selfDual_bound_of_heat {R r V K F H a : ℝ} (ha : 0 ≤ a)
    (he : K + R / 4 * V + F ^ 2 = H / 2)
    (hK : 0 ≤ K) (hV : 0 ≤ V) (haV : a * V ≤ F) (hR : -R ≤ r) (hr : 0 ≤ r) :
    (4 * a) ^ 2 * F ^ 2 ≤ r ^ 2 + (4 * a) ^ 2 * H := by
  linear_combination
    32 * a ^ 2 * he + 32 * a ^ 2 * hK + 8 * a * r * haV + 8 * a ^ 2 * V * hR +
      sq_nonneg (4 * a * F - r)

/-- Integrated energy bound for an ordinary solution. -/
private theorem selfDualEnergy_le_negativeScalarEnergy
    {a : ℝ} (ha : 0 ≤ a) (hm : ∀ v : Spinor, a * ‖v‖ ^ 2 ≤ ‖Spinor.moment v‖)
    {B : Bundle X SpinGaugeGroup} {θ : Solder X E4} {z : Configuration X}
    (hB : B.Regular ⊤) (hθ : B.rotationBundle.SmoothSolder ⊤ θ)
    (hz : B.SmoothConfig 2 z) (hs : (Equation.ordinary B.rotationBundle θ).operator B z = 0) :
    (4 * a) ^ 2 * (∫ x, ‖θ.sd (B.adjointGaugeBundle.curvature z.A) x‖ ^ 2 ∂θ.metric.volumeMeasure) ≤
      ∫ x, (max (-θ.metric.scalar x) 0) ^ 2 ∂θ.metric.volumeMeasure := by
  let q := Equation.ordinary B.rotationBundle θ
  have hq : q.RegularBackground B.rotationBundle := Equation.good_ordinary hB.rotationBundle hθ
  have hg : θ.metric.SmoothMetric ⊤ := hq.metric hB.rotationBundle
  have hheat : (∫ x, q.heat z x ∂θ.metric.volumeMeasure) = 0 :=
    integral_laplacian_eq_zero (hg.of_le le_top) (fun x => (hz x).norm_sq_v)
  have := hg.isLocallyFiniteMeasure
  have hH := (Equation.continuous_heat hq hz).integrable_of_hasCompactSupport
    (μ := θ.metric.volumeMeasure) (.of_compactSpace _)
  have hR : Continuous θ.metric.scalar :=
    (Bundle.SmoothFiberMetric.smooth_scalar 0 (hg.of_le le_top)).continuous
  have hR2 : Integrable (fun x => (max (-θ.metric.scalar x) 0) ^ 2) θ.metric.volumeMeasure :=
    ((hR.neg.max continuous_const).pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hz1 : B.SmoothConfig 1 z := fun x => (hz x).of_le (by norm_num)
  have hF2 := integrable_norm_sd_curv_sq hB.rotationBundle hθ hB.adjointGaugeBundle hz1.A
  calc
    _ ≤ ∫ x, (max (-θ.metric.scalar x) 0) ^ 2 +
        (4 * a) ^ 2 * q.heat z x ∂θ.metric.volumeMeasure := by
      rw [← integral_const_mul]
      apply integral_mono (hF2.const_mul _) (hR2.add (hH.const_mul _))
      intro x
      have he := Equation.heat_ordinary hB hq (hz x) (Filter.EventuallyEq.of_eq hs)
        (Filter.EventuallyEq.of_eq rfl) rfl
      have hF : θ.sd (B.adjointGaugeBundle.curvature z.A) x = Spinor.moment (z.v x) :=
        ((q.operatorWithin_eq_zero ..).1 (congrFun hs x)).1
      exact selfDual_bound_of_heat ha he (q.kineticDensity_nonneg B z x) (sq_nonneg _)
        (hF.symm ▸ hm _) (le_max_left _ _) (le_max_right _ _)
    _ = _ := by
      rw [integral_add hR2 (hH.const_mul _), integral_const_mul, hheat, mul_zero, add_zero]

/-- Topological lower bound on self-dual curvature energy. We sum over all
nodes, including the circle factor whose charge is nonpositive. -/
private theorem selfDualEnergy_lower_bound
    {B : Bundle X SpinGaugeGroup} {θ : Solder X E4} {z : Configuration X}
    (hB : B.Regular ⊤) (hθ : B.rotationBundle.SmoothSolder ⊤ θ)
    (hk : charge θ.orient B.adjointGaugeBundle ≤ target) (hz : B.SmoothConfig 2 z) :
    24 * Real.pi ^ 2 ≤
      ∫ x, ‖θ.sd (B.adjointGaugeBundle.curvature z.A) x‖ ^ 2 ∂θ.metric.volumeMeasure := by
  have ht : (∑ i, target i) = -3 := by
    norm_num [Fintype.sum_option, Fin.sum_univ_succ]
  calc
    _ = (-8 * Real.pi ^ 2) * ∑ i, target i := by rw [ht]; ring
    _ ≤ (-8 * Real.pi ^ 2) * ∑ i, charge θ.orient B.adjointGaugeBundle i :=
      mul_le_mul_of_nonpos_left (Finset.sum_le_sum fun i _ => hk i)
        (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _))
    _ ≤ _ := by
      rw [mul_sum_charge_energy hB.rotationBundle hθ hB.adjointGaugeBundle hz.A]
      exact sub_le_self _ (integral_nonneg fun _ => sq_nonneg _)

variable [ConnectedSpace X] {o : Orientation X} {P : Bundle X SO4} {q : Equation X} {n : ℕ}

/-- Gap estimate with any moment constant a. -/
public theorem CountedEndpoint.negativeScalarEnergy_lower_bound_of_moment
    (w : CountedEndpoint o P q n)
    (ht : TopologicalSphere X) (hn : n ≠ 0)
    {a : ℝ} (ha : 0 ≤ a) (hm : ∀ v : Spinor, a * ‖v‖ ^ 2 ≤ ‖Spinor.moment v‖)
    {g : Riemannian X} (hg : g.SmoothMetric ⊤) :
    (4 * a * Real.sqrt 24 * Real.pi) ^ 2 ≤ ∫ x, (max (-g.scalar x) 0) ^ 2 ∂g.volumeMeasure := by
  obtain ⟨θ, hθ, rfl, rfl, B, hB, rfl, hk, z, hz, hs⟩ := w.exists_ordinary_solution ht hn hg
  have hz' : B.SmoothConfig 2 z := fun x => (hz x).of_le le_top
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 24), mul_assoc]
  exact (mul_le_mul_of_nonneg_left (selfDualEnergy_lower_bound hB hθ hk hz') (sq_nonneg _)).trans
    (selfDualEnergy_le_negativeScalarEnergy ha hm hB hθ hz' hs)

private def momentBound : ℝ := Classical.epsilon fun a =>
  0 < a ∧ ∀ v : Spinor, a * ‖v‖ ^ 2 ≤ ‖Spinor.moment v‖

private theorem momentBound_spec :
    0 < momentBound ∧ ∀ v : Spinor, momentBound * ‖v‖ ^ 2 ≤ ‖Spinor.moment v‖ :=
  Classical.epsilon_spec Spinor.moment_coercive

/-- A uniform curvature gap obtained from the moment map coercivity constant. -/
public def scalarGap : ℝ := 4 * momentBound * Real.sqrt 24 * Real.pi

public theorem scalarGap_pos : 0 < scalarGap := by
  have := momentBound_spec.1
  unfold scalarGap
  positivity

/-- Uniform lower bound on the L² size of the negative part of scalar
curvature for every metric. -/
public theorem CountedEndpoint.scalarGap_sq_le_negativeScalarEnergy
    (w : CountedEndpoint o P q n) (ht : TopologicalSphere X) (hn : n ≠ 0)
    {g : Riemannian X} (hg : g.SmoothMetric ⊤) :
    scalarGap ^ 2 ≤ ∫ x, (max (-g.scalar x) 0) ^ 2 ∂g.volumeMeasure :=
  w.negativeScalarEnergy_lower_bound_of_moment ht hn momentBound_spec.1.le momentBound_spec.2 hg

end Yamabe.RoundObstruction

end

end OAI
