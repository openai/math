module

public import OAI.Yamabe.Localization.InitialRigidityStatement
public import OAI.Yamabe.Localization.RegularOrbitTube
public import OAI.Yamabe.Localization.IntegratedVanishing
import OAI.Yamabe.Monopole.DefectEstimate
import OAI.Yamabe.Clutching.ChargeSplitting
import OAI.Yamabe.Manifolds.Bundle.GaugeIsomorphisms
import OAI.Yamabe.Monopole.SpinOriented
import OAI.Yamabe.Manifolds.Orientation.Stokes
import OAI.Yamabe.Manifolds.Solder.Integral
import OAI.Yamabe.Manifolds.Solder.Smooth
import OAI.Yamabe.Manifolds.Solder.Frame
import OAI.Yamabe.Manifolds.Solder.OrientationRegularity
import OAI.Yamabe.Manifolds.Form.Pullback
import OAI.Yamabe.Manifolds.Bundle.VectorSections
import OAI.Yamabe.Manifolds.Riemannian.Regularity

namespace OAI

/-!
A nonpositive integral majorizes the error from a normal perturbation of a regular spinor.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

public section
namespace Yamabe.Localization.InitialSolution.Exact.Calibrated

open Manifolds Monopole MeasureTheory Set
open scoped NormedInstances

venues X E
variable [CompactSpace X] [Boundaryless X] [Nonempty X]
  {q : Equation X} {B : Bundle X SpinGaugeGroup} {z : Configuration X}
  {a : X → TwistedAlmostKahler E} {k : Calibration.Coefficients} {t H L : ℝ}
  (h : Calibrated a k t H L q B)
  [IsFiniteMeasure q.metric.volumeMeasure]
include h

omit [FiniteDimensional ℝ E] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [CompactSpace X] [Boundaryless X] [Nonempty X] [IsFiniteMeasure
    q.metric.volumeMeasure] in
lemma solder : B.rotationBundle.SmoothSolder ⊤ q.solderForm :=
  fun x => h.equation.solder x (mem_univ x)

/-- The current-divergence term. -/
private lemma current {J : Form X ℝ 3}
    (hJ : ((1 : VectorBundle X ℝ).forms 3).SmoothSection ⊤ J) :
    Integrable (q.solderForm.topScalar (exteriorDerivative J)) q.metric.volumeMeasure ∧
      ∫ x, q.solderForm.topScalar (exteriorDerivative J) x ∂q.metric.volumeMeasure = 0 := by
  constructor
  · have sm : Smooth ⊤ (q.solderForm.topScalar (exteriorDerivative J)) :=
      fun x => (h.solder x).smoothWithin_topScalar ((hJ x).exteriorDerivative (n := ⊤))
    exact sm.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  · exact (h.solder.integral_topScalar _).trans
      (Orientation.stokes_zero (n := 3)
        (q.solderForm.finrank (h.solder (Classical.arbitrary X)).isInvertible)
        h.solder.orient (hJ.of_le le_top) (.of_compactSpace _))

omit [Nonempty X] [IsFiniteMeasure q.metric.volumeMeasure] in
/-- Node-B square on the positive side. -/
private lemma cost (hz : B.SmoothConfig ⊤ z) :
    Integrable (fun x => ‖DualityComponents.partB (q.Fplus B z.A x)‖ ^ 2) q.metric.volumeMeasure ∧
      q.metric.volumeMeasure.real univ ≤
        ∫ x, ‖DualityComponents.partB (q.Fplus B z.A x)‖ ^ 2 ∂q.metric.volumeMeasure := by
  have reg (n) : B.adjointGaugeBundle.SmoothConnection n z.A := fun x => SmoothWithin.of_le (hz.A x) le_top
  constructor
  · exact Clutching.integrable_norm_node_sd_curv_sq h.bundle.rotationBundle h.solder
      h.bundle.adjointGaugeBundle (reg 1) (some 1)
  · have e := Clutching.mul_charge_energy h.bundle.rotationBundle h.solder h.bundle.adjointGaugeBundle (reg 2) (some 1)
    rw [h.target, Clutching.target_some, mul_neg_one, neg_mul, neg_neg] at e
    rw [h.volume]
    exact e.le.trans (sub_le_self _ (integral_nonneg fun _ => sq_nonneg _))

/-- Error estimate under a pointwise bound on the normal perturbation. -/
lemma integralBound :
    ∃ c > 0, ∃ C ≥ 0, ∃ r > 0,
      ∀ (v w : X → Spinor) {z : Configuration X},
        (∀ x, (a x).distRegularOrbit (q.solderForm x) (v x) = 0) →
        (∀ x, NormalToGaugeOrbit (v x) (w x)) →
        (∀ x, ‖w x‖ < r) →
        B.SmoothConfig ⊤ z → (∀ x, z.v x = v x + w x) →
        NonpositiveMajorant q.metric.volumeMeasure (fun x => c * (q.kineticDensity B z x + ‖w x‖ ^ 2) -
          C * ‖q.operator B z x‖ ^ 2) := by
  have hL := (h.low (Classical.arbitrary X)).trans (h.high _)
  obtain ⟨C, hC, est⟩ := Defect.exists_estimates h.good hL 2
  have high := h.good.one_le_high L
  have hc : 0 < (k.estimateConstant L)⁻¹ := inv_pos.mpr (zero_lt_one.trans_le high)
  obtain ⟨r, hr, tube⟩ := normal_tube E
  refine ⟨_, hc, C, zero_le_one.trans hC, _, lt_min hr hc, ?_⟩
  intro v w z hv hw small hz perturb
  have short x := lt_min_iff.mp (small x)
  obtain ⟨J, J₂, bound⟩ := est t H a h.bundle h.equation hz
  have unit x := (regularSpinor (hv x)).norm
  have rail x : ‖z.v x‖ ≤ 2 := by
    rw [perturb, ← one_add_one_eq_two]
    exact (norm_add_le ..).trans (add_le_add (unit x).le
      ((short x).2.le.trans (inv_le_one_of_one_le₀ high)))
  have atPoint x := bound x (h.almostKahler x)
    (h.alpha ▸ Filter.EventuallyEq.rfl)
    (h.prescription x) (h.low x) (h.high x) (h.short_bound x) (h.torsion_bound x) (rail x)
  obtain ⟨hj, hj0⟩ := current h (fun x => (atPoint x).smooth₁)
  obtain ⟨hpay, hpay0⟩ := cost h hz
  refine nonpositiveMajorant_of_div_compensated _ _ _ _ hj hpay hj0 hpay0 ?_
  intro x
  obtain ⟨er, ea⟩ := tube (hv x) (hw x) (short x).1
  rw [← perturb x] at er ea
  have key := (atPoint x).primary 0 (.inr (.inr ⟨er.le.trans (short x).2.le, le_rfl⟩))
  rw [ea, add_zero] at key
  rw [le_sub_iff_add_le, sub_add_eq_add_sub, sub_le_iff_le_add]
  exact key

end Yamabe.Localization.InitialSolution.Exact.Calibrated

end

end OAI
