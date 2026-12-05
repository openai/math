module

public import OAI.Yamabe.Localization.BootstrapConstants
import OAI.Yamabe.Monopole.SpinorLaplacian
import OAI.Yamabe.Localization.UniformBounds
import OAI.Yamabe.Localization.CutoffProperties
import OAI.Yamabe.Manifolds.LaplacianIntegrals
import OAI.Yamabe.Monopole.Background
import OAI.Yamabe.Manifolds.Bundle.ConfigRegularity

namespace OAI

/-!
# Maximum control; flux; the auxiliary ordinary piece
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

noncomputable section

namespace Yamabe.Localization.Energy.Bootstrap

open Manifolds Monopole Clutching
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped Yamabe.NormedInstances

venues X E
variable [CompactSpace X]

variable {A C ε e t : ℝ}
variable {b : HybridGeometry X} {o : Orientation X} {q : Equation X} {B : Bundle X SpinGaugeGroup} {z : Configuration X}
variable {d r : X → ℝ}

private theorem bounded (hA : 1 ≤ A) (hC : A ≤ C)
    (h : EstimateHypotheses b o q B z A C t) :
    let D := HybridGeometry.controlConstant A C
    let M := Equation.maxBound D
    Bounded q B z (max M (D * (1 + M ^ 2))) := by
  intro D M
  have hD := HybridGeometry.one_le_controlConstant A C
  have hctrl := h.associatedEquation.control h.bundle.rotationBundle h.base h.bound hA (hA.trans hC)
  have hv (x) : ‖z.v x‖ ≤ M :=
    Equation.bound_of_compact h.bundle h.associatedEquation.good (h.config.of_le le_top) h.op hD hctrl
      (fun y hy => (h.edge y hy).trans hD) x
  refine ⟨fun x => (hv x).trans (le_max_left _ _), fun x => ?_⟩
  have heq : q.Fplus B z.A x = q.prescription x (z.v x) :=
    ((q.operatorWithin_eq_zero ..).mp (congrFun h.op x)).1
  have hg := h.associatedEquation.growth h.bundle.rotationBundle h.base h.bound hA (hA.trans hC) x (z.v x)
  rw [heq]
  exact hg.trans ((mul_le_mul_of_nonneg_left (by
    exact add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) (hv x) _))
    (zero_le_one.trans hD)).trans (le_max_right _ _))

public theorem exists_apriori (hA : 1 ≤ A) (hC : A ≤ C) :
    ∃ L ≥ 1, APriori A C L := by
  let D := HybridGeometry.controlConstant A C
  let M := Equation.maxBound D
  have hD : 1 ≤ D := HybridGeometry.one_le_controlConstant A C
  refine ⟨max M (D * (1 + M ^ 2)),
    (hD.trans (Equation.le_maxBound hD)).trans (le_max_left _ _), ?_⟩
  exact fun h => bounded hA hC h

omit [LocallyCompactSpace X] in
public theorem heat_zero [Boundaryless X] (h : EstimateHypotheses b o q B z A C t) :
    heatFlux q z = 0 := by
  have hg : q.metric.SmoothMetric 1 := by
    rw [h.associatedEquation.metric]
    intro x
    exact ⟨(h.base.g x).1.of_le le_top, (h.base.g x).2⟩
  exact integral_laplacian_eq_zero hg (h.config.norm_sq_v.of_le le_top)

omit [CompactSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace
    X] [Unparameterized X] in
public theorem aux_piece (s : BootstrapConstants A C) (h : AuxiliaryHypotheses o q B z) :
    EstimateHypotheses (HybridGeometry.ordinary q.metric) o q B z A C t ∧
    (HybridGeometry.ordinary q.metric).CutoffControl (HybridGeometry.torsionTolerance A) C 0 0 ∧
    (entry (HybridGeometry.ordinary q.metric) o q B z 0 0 s.ρ).VanishingCutoffTerms := by
  let b := HybridGeometry.ordinary q.metric
  have hσ (x) : b.σ x = 0 := rfl
  refine ⟨?_, ?_, ?_⟩
  · have hg := h.good.metric h.bundle.rotationBundle
    have hC : 0 ≤ C := zero_le_one.trans (s.hA.trans s.hC)
    have hb : b.Bound A C :=
      HybridGeometry.bound_ordinary A hg (fun x => (neg_nonpos.mpr hC).trans (h.scalar x))
    refine ⟨HybridGeometry.good_ordinary o hg, hb, ?_, h.bundle, h.config, h.op, h.edge⟩
    refine ⟨h.good, h.orient, rfl, ?_⟩
    exact h.ordinary.trans (HybridGeometry.equation_of_σ_zero (funext hσ) ..).symm
  · refine ⟨fun x hx => False.elim (hx.ne (hσ x).symm),
      fun _ => le_rfl, integrable_zero .., fun _ => ⟨le_rfl, zero_le_one⟩,
      measurable_const, ?_⟩
    intro x _
    refine Or.inr ⟨hσ x, ?_⟩
    change (max 0 (-q.metric.scalar x)) ^ 2 ≤ C * 0
    rw [max_eq_left (neg_nonpos.mpr (h.scalar x))]
    simp
  · have hχ (x) : b.energyCutoff x = 0 := HybridGeometry.energyCutoff_zero (by rw [hσ]; norm_num)
    constructor
    · change (∫ x, b.energyCutoff x ∂b.g.volumeMeasure) = _
      simp [hχ]
    · exact integral_zero ..
    · change regularOrbitIntegral b q z = _
      simp [regularOrbitIntegral, regularOrbitDensity, hχ]
    · change transitionIntegral b q z 0 s.ρ = _
      simp [transitionIntegral, transitionDensity]

end Yamabe.Localization.Energy.Bootstrap

end

end OAI
