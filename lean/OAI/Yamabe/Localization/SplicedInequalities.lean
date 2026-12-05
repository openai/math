module

public import OAI.Yamabe.Localization.EnergySpliceCalculus
public import OAI.Yamabe.Localization.EnergySpliceDef
import OAI.Yamabe.Localization.DensityRegularity
import OAI.Yamabe.Localization.UniformBounds
import OAI.Yamabe.Monopole.CalibrationExistence
import OAI.Yamabe.Monopole.DefectEstimate
import OAI.Yamabe.Monopole.SpinorLaplacian
import OAI.Yamabe.Manifolds.Bundle.SpinorNorm
import OAI.Yamabe.Monopole.SpinOriented
import OAI.Yamabe.Manifolds.Bundle.VectorSections
import OAI.Yamabe.Manifolds.Riemannian.Regularity
import OAI.Yamabe.Manifolds.ChartCalculus
import OAI.Yamabe.Manifolds.Space.Local
import OAI.Yamabe.Manifolds.Bundle.Basic

namespace OAI

/-!
# The spliced inequalities

Given a EstimateHypotheses solution with quantitative bounds, put the local defect
estimates into the splicing calculation, integrate, and use Stokes.

Constants:

* A, C, M: geometry (two scales), solution
* D = chiCost * C: bounds dχ in solder norm
* T: twisted almost-Kähler defect estimate cost
* W: large bound for WB (also bounds spin)
* J: cutoff slip coefficient (twisted almost-Kähler and WB)
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

noncomputable section
namespace Yamabe.Localization.Energy.Splice

open Manifolds Monopole
open MeasureTheory Set Filter Topology
open scoped Yamabe.NormedInstances

variable {A C M T W J : ℝ}

/-- Choice of geometry-independent constants for the two local estimates. -/
private structure Costs (A C M T W J : ℝ) : Prop where
  one_le_A : 1 ≤ A
  one_le_C : 1 ≤ C
  T_nonneg : 0 ≤ T
  estimates : Defect.Estimates Calibration.coefficients (HybridGeometry.maxWeight A) M T
  one_le_W : 1 ≤ W
  leW_C : C ≤ W
  leW_M : M ≤ W
  controlConstant_le_W : HybridGeometry.controlConstant A C ≤ W
  leJ_almostKahler : 16 * T * (HybridGeometry.cutoffBound * C) ≤ J
  leJ_weitzenbock : 2 * W * (HybridGeometry.cutoffBound * C) ≤ J

private theorem exists_costs (hA : 1 ≤ A) (hC : 1 ≤ C) (M : ℝ) :
    ∃ T W J, Costs A C M T W J := by
  obtain ⟨T, hT, est⟩ := Defect.exists_estimates Calibration.coefficients_good (HybridGeometry.low_le_maxWeight hA) M
  let W := max C (max M (HybridGeometry.controlConstant A C))
  have cw : C ≤ W := le_max_left ..
  let D := HybridGeometry.cutoffBound * C
  exact ⟨T, W, max (16 * T * D) (2 * W * D),
    hA, hC, zero_le_one.trans hT, est, hC.trans cw, cw,
    le_max_of_le_right (le_max_left ..), le_max_of_le_right (le_max_right ..),
    le_max_left .., le_max_right ..⟩

section PerPiece

venues X E
variable [CompactSpace X]

private structure Piece (b : HybridGeometry X) (o : Orientation X) (q : Equation X)
    (B : Bundle X SpinGaugeGroup) (z : Configuration X)
    (A C t M T W J : ℝ) (d r : X → ℝ) : Prop extends EstimateHypotheses b o q B z A C t where
  costs : Costs A C M T W J
  marked : b.CutoffControl (HybridGeometry.torsionTolerance A) C d r
  spin : ∀ x, ‖z.v x‖ ≤ M
  sd : ∀ x, ‖q.Fplus B z.A x‖ ≤ M

namespace Piece

variable {b : HybridGeometry X} {o : Orientation X} {q : Equation X} {B : Bundle X SpinGaugeGroup} {z : Configuration X} {t : ℝ}
    {d r : X → ℝ}
    (p : Piece b o q B z A C t M T W J d r) {x : X}
include p

omit [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel
    X ⊤] [CompactSpace X] in
private lemma solder : B.rotationBundle.SmoothSolder ⊤ q.solderForm :=
  fun x => p.associatedEquation.good.solder x (mem_univ _)

omit [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel
    X ⊤] [CompactSpace X] in
private lemma cfg2 : B.SmoothConfig 2 z :=
  fun x => ⟨Bundle.SmoothSectionWithin.of_le (p.config x).1 le_top, Bundle.SmoothSectionWithin.of_le (p.config x).2 le_top⟩

private lemma integrable (f : X → ℝ) (hf : Continuous f) : Integrable f q.metric.volumeMeasure :=
  p.toEstimateHypotheses.regular.integrable hf

omit [CompactSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace
    X] [Unparameterized X] [RegularModel X ⊤] in
private lemma chi_eventually_zero (hx : b.σ x < 0.6) :
    b.energyCutoff =ᶠ[𝓝 x] fun _ => 0 :=
  (p.base.σ.continuous.continuousAt.eventually (gt_mem_nhds hx)).mono
    (fun _ hy => HybridGeometry.energyCutoff_zero (le_of_lt hy))

omit [CompactSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace
    X] [Unparameterized X] [RegularModel X ⊤] in
private lemma supports (hx : x ∈ tsupport b.energyCutoff) : 0.4 < b.σ x := by
  by_contra! h
  have z : b.σ x < 0.6 := lt_of_le_of_lt h (by norm_num)
  exact notMem_tsupport_iff_eventuallyEq.mpr (p.chi_eventually_zero z) hx

omit [CompactSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace
    X] [Unparameterized X] [RegularModel X ⊤] in
private lemma supports_pos (hx : x ∈ tsupport b.energyCutoff) : 0 < b.σ x :=
  lt_trans (by norm_num) (p.supports hx)

omit [CompactSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace
    X] [Unparameterized X] in
private lemma cut : Cut q.solderForm b.energyCutoff d (HybridGeometry.cutoffBound * C) := by
  have dn := mul_nonneg (zero_le_one.trans HybridGeometry.one_le_cutoffBound)
    (zero_le_one.trans p.costs.one_le_C)
  refine ⟨p.base.energyCutoff, fun x hx => p.marked.inside x (p.supports_pos hx), ?_, ?_⟩
  · intro x
    refine ContinuousLinearMap.opNorm_le_bound _ dn fun v => ?_
    rw [ContinuousLinearMap.comp_apply]
    apply le_of_sq_le_sq _ (mul_nonneg dn (norm_nonneg _))
    rw [Real.norm_eq_abs, sq_abs, mul_pow]
    refine le_trans ((p.bound x).energyCutoffDerivative (p.base x) _) ?_
    have eq : b.g x ((q.solderForm x).inverse v) ((q.solderForm x).inverse v) = ‖v‖ ^ 2 := by
      rw [← p.associatedEquation.metric, Equation.metric, Solder.metric_apply,
        (p.solder.isInvertible x).self_apply_inverse]
      exact real_inner_self_eq_norm_sq v
    rw [eq]
    exact mul_le_of_le_one_right (by positivity) (b.energyCutoff_le_one x)
  · intro x hd
    rcases p.marked.clear x hd with ⟨hx, _⟩ | ⟨hx, _⟩
    · have lo : 0.8 < b.σ x := by rw [hx]; norm_num
      have he : b.energyCutoff =ᶠ[𝓝 x] fun _ => 1 :=
        (p.base.σ.continuous.continuousAt.eventually (lt_mem_nhds lo)).mono
          (fun _ hy => HybridGeometry.energyCutoff_one (le_of_lt hy))
      rw [diff_congr he, diff_const]
    · rw [diff_congr (p.chi_eventually_zero (by rw [hx]; norm_num)), diff_const]

omit [CompactSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace
    X] [Unparameterized X] in
private lemma almostKahler_currents :
    ∃ J₁ J₂, ∀ x ∈ tsupport b.energyCutoff,
      Defect.AtPoint T (HybridGeometry.calibrationBound A) t b.kahlerData q B z J₁ J₂ x := by
  obtain ⟨J₁, J₂, est⟩ := p.costs.estimates t (HybridGeometry.weightFactor A) b.kahlerData
    p.bundle p.associatedEquation.good p.config
  refine ⟨J₁, J₂, fun x hx => ?_⟩
  have lo := p.supports hx
  have pos := p.supports_pos hx
  have hw := (p.bound x).weight p.costs.one_le_A pos
  refine est x (p.associatedEquation.valid p.base pos) (p.associatedEquation.α_eq_almostKahler p.base lo)
    (p.associatedEquation.prescription_eq_almostKahler lo) hw.1 hw.2 ?_ ?_ (p.spin x)
  · rw [p.associatedEquation.metric]; exact ((p.bound x).almostKahler pos).p
  · rw [p.associatedEquation.metric]; exact (p.bound x).torsion p.costs.one_le_A pos

omit [CompactSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace
    X] [Unparameterized X] [RegularModel X ⊤] in
private lemma almostKahler {J₁ J₂}
    (est : Defect.AtPoint T (HybridGeometry.calibrationBound A) t b.kahlerData q B z J₁ J₂ x)
    (hx : b.energyCutoff x ≠ 0) :
    CalibratedEstimates (HybridGeometry.torsionTolerance A) T (Real.exp (-t)) (d x) (r x) (b.energyCutoff x)
      (q.kineticDensity B z x)
      ((b.kahlerData x).distCalibratedOrbits (q.solderForm x) (z.v x))
      ((b.kahlerData x).distRegularOrbit (q.solderForm x) (z.v x))
      (‖DualityComponents.partB (q.Fplus B z.A x)‖ ^ 2)
      (‖DualityComponents.partH (q.Fplus B z.A x)‖ ^ 2)
      (q.solderForm.topScalar (exteriorDerivative J₁) x)
      (q.solderForm.topScalar (exteriorDerivative J₂) x) := by
  have op0 : q.operator B z x = 0 := congrFun p.op x
  have pr := est.primary
  rw [op0, norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero, add_zero] at pr
  refine ⟨pr T (.inl le_rfl), fun hd => ?_, est.secondary op0⟩
  rcases p.marked.clear x hd with ⟨eq, h⟩ | ⟨eq, _⟩
  · refine ⟨HybridGeometry.energyCutoff_one (by rw [eq]; norm_num), ?_⟩
    rcases h with small | ramp
    · rw [← p.associatedEquation.metric] at small
      exact .inl (pr _ (.inr (.inl ⟨small, le_rfl⟩)))
    · refine .inr ⟨ramp, fun hg => ?_⟩
      have v := pr 0 (.inr (.inr ⟨hg, le_rfl⟩))
      rw [add_zero] at v
      exact v
  · exact (hx (HybridGeometry.energyCutoff_zero (by rw [eq]; norm_num))).elim

omit [CompactSpace X] in
private lemma weitzenbock (hx : b.energyCutoff x ≠ 1) :
    q.kineticDensity B z x + (4 * W)⁻¹ * (‖z.v x‖ ^ 4 + ‖q.Fplus B z.A x‖ ^ 2) +
      ‖DualityComponents.partB (q.Fplus B z.A x)‖ ^ 2 ≤ q.heat z x + Equation.energyBound W * d x := by
  have hr : B.rotationBundle.Regular ⊤ := p.bundle.push SpinGaugeGroup.rot
  have hc := p.associatedEquation.control hr p.base p.bound p.costs.one_le_A p.costs.one_le_C x
  rw [← div_eq_inv_mul]
  refine le_trans ?_ (Equation.heat_energy p.bundle p.associatedEquation.good (p.cfg2 x)
    (by rw [p.op]) p.costs.one_le_W
    (hc.mono (HybridGeometry.one_le_controlConstant _ _) p.costs.controlConstant_le_W) ((p.sd x).trans p.costs.leW_M)
    (p.marked.d_nonneg x) ?_)
  · exact add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) (DualityComponents.parts.norm_left_le _) 2)
  intro hd
  rcases p.marked.clear x hd with ⟨eq, _⟩ | ⟨eq, small⟩
  · exact (hx (HybridGeometry.energyCutoff_one (by rw [eq]; norm_num))).elim
  · have lo : b.σ x < 0.2 := by rw [eq]; norm_num
    refine ⟨p.associatedEquation.α_eq_lc p.base lo, p.associatedEquation.prescription_eq_ordinary lo, ?_⟩
    rw [p.associatedEquation.metric, max_comm]
    exact small.trans (mul_le_mul_of_nonneg_right p.costs.leW_C (p.marked.d_nonneg x))

private lemma heat (rule : GradientRule) :
    ∃ c0, ZeroIntegralTerm q.metric.volumeMeasure c0 ∧
      ∀ x, CurrentProductRule J (d x) (b.energyCutoff x) (q.kineticDensity B z x) (q.heat z x) (c0 x) := by
  have hw := zero_le_one.trans p.costs.one_le_W
  have sm : Smooth ⊤ (fun x => ‖z.v x‖ ^ 2) := fun x => (p.config x).norm_sq_v
  refine p.cut.heat rule p.solder.metric p.solder.isInvertible p.integrable
    (mul_nonneg (by norm_num) hw) p.costs.leJ_weitzenbock (q.kineticDensity B z) sm (fun x => ?_)
  exact (Equation.diff_norm_sq_bound p.bundle p.associatedEquation.good (p.cfg2 x)).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((p.spin x).trans p.costs.leW_M) (by norm_num))
      (Real.sqrt_nonneg _))

end Piece
end PerPiece

private theorem splice (rule : GradientRule) (costs : Costs A C M T W J)
    {ρ L : ℝ}
    (works : PointwiseEstimate (HybridGeometry.torsionTolerance A) T (4 * W)⁻¹ (Equation.energyBound W) J ρ L) :
    SpliceBounds A C M ρ L := by
  intro X E _ _ _ _ _ _ _ _ _ _ _ _ _ b o q B z t d r ready marked spin sd
  have p : Piece b o q B z A C t M T W J d r := ⟨ready, costs, marked, spin, sd⟩
  obtain ⟨J₁, J₂, est⟩ := p.almostKahler_currents
  obtain ⟨c1, cor1, currentProductRule₁⟩ := p.cut.current p.solder p.integrable costs.T_nonneg costs.leJ_almostKahler
    (q.kineticDensity B z) J₁ (fun x hx => (est x hx).smooth₁) (fun x hx => (est x hx).norm₁)
  obtain ⟨c2, cor2, currentProductRule₂⟩ := p.cut.current p.solder p.integrable costs.T_nonneg costs.leJ_almostKahler
    (q.kineticDensity B z) J₂ (fun x hx => (est x hx).smooth₂) (fun x hx => (est x hx).norm₂)
  obtain ⟨c0, cor0, currentProductRule₀⟩ := p.heat rule
  have reg := ready.regular
  rw [← ready.associatedEquation.metric]
  have id : Integrable d q.metric.volumeMeasure := ready.associatedEquation.metric.symm ▸ marked.d_integrable
  refine integrated (reg.integrable reg.actionDensity) (reg.integrable reg.orbitDistanceDensity)
    ready.integrable_sd_partB ready.integrable_sd_partH (reg.integrable reg.chi)
    (reg.integrable (Equation.continuous_heat ready.associatedEquation.good p.cfg2)) id
    (reg.integrable reg.regularOrbitDensity) (reg.transition ρ marked.r_measurable marked.r_mem)
    cor0 cor1 cor2 (fun x => ?_)
  unfold actionDensity orbitDistanceDensity regularOrbitDensity transitionDensity
  refine works {
    δ_nonneg := (Real.exp_pos _).le
    b_nonneg := marked.d_nonneg x
    r_nonneg := (marked.r_mem x).1
    χ_nonneg := b.energyCutoff_nonneg x
    χ_le := b.energyCutoff_le_one x
    k_nonneg := q.kineticDensity_nonneg B z x
    v_nonneg := by positivity
    h_le := ?_
    almostKahler := fun hx => p.almostKahler (est x (subset_tsupport _ hx)) hx
    weitzenbock := p.weitzenbock
    currentProductRule₀ := currentProductRule₀ x
    currentProductRule₁ := currentProductRule₁ x
    currentProductRule₂ := currentProductRule₂ x
  }
  exact (pow_le_pow_left₀ (norm_nonneg _) (DualityComponents.parts.norm_right_le _) 2).trans
    (le_add_of_nonneg_left (by positivity))

public theorem apply_rule (rule : GradientRule)
    (hA : 1 ≤ A) (hC : A ≤ C) (M : ℝ) :
    ∃ ρ > 0, ∃ L ≥ 1, SpliceBounds A C M ρ L := by
  obtain ⟨T, W, J, costs⟩ := exists_costs hA (hA.trans hC) M
  have hw : 0 < (4 * W)⁻¹ :=
    inv_pos.mpr (mul_pos (by norm_num) (zero_lt_one.trans_le costs.one_le_W))
  obtain ⟨ρ, hρ, L, hL, works⟩ := exists_pointwise_estimate (HybridGeometry.torsionTolerance_pos hA) costs.T_nonneg hw
    (zero_le_one.trans (Equation.one_le_energyBound costs.one_le_W)) J
  exact ⟨ρ, hρ, L, hL, splice rule costs works⟩

end Yamabe.Localization.Energy.Splice

end

end OAI
