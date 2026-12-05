module

public import OAI.Yamabe.Localization.BootstrapConstants
import OAI.Yamabe.Clutching.ChargeSplitting
import OAI.Yamabe.Localization.DensityRegularity
import OAI.Yamabe.Manifolds.Bundle.ConfigRegularity
import Mathlib.Tactic.LinearCombination

namespace OAI

/-!
The Chern–Weil formula relates the integrals of self-dual and anti-self-dual curvature to the
topological charge.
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
variable {ρ : ℝ}

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [CompactSpace X] in
private theorem solder (h : EstimateHypotheses b o q B z A C t) :
    B.rotationBundle.SmoothSolder ⊤ q.solderForm :=
  fun x => h.associatedEquation.good.solder x (mem_univ _)

private theorem sd_eq (h : EstimateHypotheses b o q B z A C t) :
    (∫ x, ‖q.Fplus B z.A x‖ ^ 2 ∂q.metric.volumeMeasure) =
      (∫ x, ‖DualityComponents.partB (q.Fplus B z.A x)‖ ^ 2 ∂q.metric.volumeMeasure) +
      (∫ x, ‖DualityComponents.partH (q.Fplus B z.A x)‖ ^ 2 ∂q.metric.volumeMeasure) := by
  rw [← integral_add h.integrable_sd_partB h.integrable_sd_partH]
  exact integral_congr_ae (Eventually.of_forall fun x => (DualityComponents.parts.norm_sq_add _).symm)

private theorem asd_le (h : EstimateHypotheses b o q B z A C t) :
    (∫ x, ‖DualityComponents.partB (q.Fminus B z.A x)‖ ^ 2 ∂q.metric.volumeMeasure) ≤
      (∫ x, ‖q.Fminus B z.A x‖ ^ 2 ∂q.metric.volumeMeasure) := by
  have hp := h.bundle.rotationBundle
  have hB := h.bundle.adjointGaugeBundle
  have hA : B.adjointGaugeBundle.SmoothConnection 1 z.A := (h.config.of_le le_top).A
  exact integral_mono (integrable_norm_node_asd_curv_sq hp (solder h) hB hA (some 1))
    (integrable_norm_asd_curv_sq hp (solder h) hB hA)
    (fun _ => pow_le_pow_left₀ (norm_nonneg _) (DualityComponents.parts.norm_left_le _) _)

public theorem balance (h : EstimateHypotheses b o q B z A C t) :
    (entry b o q B z d r ρ).Balance := by
  let a := entry b o q B z d r ρ
  let m := ∫ x, ‖DualityComponents.partB (q.Fminus B z.A x)‖ ^ 2 ∂q.metric.volumeMeasure
  have hp := h.bundle.rotationBundle
  have hB := h.bundle.adjointGaugeBundle
  have hA : B.adjointGaugeBundle.SmoothConnection 1 z.A := (h.config.of_le le_top).A
  have hb : a.cw (some 1) = a.sdB - m := by
    have := intF_chernWeil hp (solder h) hB hA (some 1)
    rw [h.associatedEquation.orient] at this
    exact this
  have hsum : (∑ i, a.cw i) = a.sdB + a.sdH - a.asd := by
    have := sum_intF_chernWeil hp (solder h) hB hA
    rw [h.associatedEquation.orient] at this
    exact this.trans (congrArg (· - a.asd) (sd_eq h))
  have hm : 0 ≤ m := integral_nonneg fun _ => sq_nonneg _
  have hm' : m ≤ a.asd := asd_le h
  change a.Balance
  refine ⟨hm.trans hm', hsum, hb.trans_le (sub_le_self _ hm), ?_⟩
  rw [hsum, hb]
  linear_combination hm'

variable [Boundaryless X]

private theorem volume_gt_one : 1 < volumeTarget :=
  calc
    _ < 8 * (2:ℝ) ^ 2 := by norm_num
    _ ≤ volumeTarget := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) Real.two_le_pi _) (by norm_num)

private theorem surplus_eq (h : EstimateHypotheses b o q B z A C t) (i : Node) :
    (entry b o q B z d r ρ).surplus i =
      volumeTarget * (target i - charge o B.adjointGaugeBundle i) := by
  have hp := h.bundle.rotationBundle
  have hB := h.bundle.adjointGaugeBundle
  have hA₁ : B.adjointGaugeBundle.SmoothConnection 1 z.A := (h.config.of_le le_top).A
  have hA₂ : B.adjointGaugeBundle.SmoothConnection 2 z.A := (h.config.of_le le_top).A
  have heq := (intF_chernWeil hp (solder h) hB hA₁ i).trans
    (mul_charge_energy hp (solder h) hB hA₂ i).symm
  rw [h.associatedEquation.orient] at heq
  change o.integralForm univ (chernWeil B.adjointGaugeBundle z.A i) + _ = _
  rw [heq]
  unfold volumeTarget
  ring

public theorem surplus_nonneg (h : EstimateHypotheses b o q B z A C t)
    (hc : charge o B.adjointGaugeBundle ≤ target) (i : Node) :
    0 ≤ (entry b o q B z d r ρ).surplus i := by
  rw [surplus_eq h]
  exact mul_nonneg (zero_le_one.trans volume_gt_one.le) (sub_nonneg.mpr (hc i))

public theorem eq_target (h : EstimateHypotheses b o q B z A C t)
    (hc : charge o B.adjointGaugeBundle ≤ target)
    (hg : chargeLattice (charge o B.adjointGaugeBundle))
    (hs : (∑ i, (entry b o q B z d r ρ).surplus i) ≤ 1) :
    charge o B.adjointGaugeBundle = target := by
  refine le_antisymm hc (fun i => chargeLattice_target.le_of_lt_add_one hg ?_)
  have hi : (entry b o q B z d r ρ).surplus i ≤ 1 :=
    (Finset.single_le_sum (fun j _ => surplus_nonneg h hc j) (Finset.mem_univ i)).trans hs
  rw [surplus_eq h] at hi
  have hp := zero_lt_one.trans volume_gt_one
  apply lt_of_mul_lt_mul_left _ hp.le
  linear_combination hi + volume_gt_one

end Yamabe.Localization.Energy.Bootstrap

end

end OAI
