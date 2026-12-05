module

public import OAI.Yamabe.Localization.EnergyRegular
public import OAI.Yamabe.Localization.EnergyHypotheses
public import OAI.Yamabe.Monopole.CalibrationProjection
import OAI.Yamabe.Localization.EnergyWeighted
import OAI.Yamabe.Localization.CutoffProperties
import OAI.Yamabe.Manifolds.Density.MetricMeasure
import OAI.Yamabe.Clutching.ChargeSplitting
import OAI.Yamabe.Monopole.KineticEnergy
import OAI.Yamabe.Manifolds.Bundle.ConfigRegularity

namespace OAI

/-!
# Densities: regularity proofs
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

namespace Yamabe.Localization.Energy.Regularity

open Manifolds Monopole Clutching
open MeasureTheory Set Filter Topology
open scoped Yamabe.NormedInstances

venues X E

variable [CompactSpace X]
variable {b : HybridGeometry X} {o : Orientation X} {q : Equation X} {B : Bundle X SpinGaugeGroup} {z : Configuration X}

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [CompactSpace X] in
private theorem root {f : X → ℝ} (hf : ∀ x, 0 ≤ f x)
    (h : Smooth ⊤ (fun x => f x ^ 2)) :
    Continuous f :=
  h.continuous.sqrt.congr (fun x => Real.sqrt_sq (hf x))

public theorem regular
    (hb : b.Regular o) (hq : q.RegularBackground B.rotationBundle)
    (ho : q.solderForm.orient = o) (hg : q.metric = b.g)
    (hB : B.Regular ⊤) (hz : B.SmoothConfig ⊤ z) : RegularDensities b q B z := by
  have hθ : B.rotationBundle.SmoothSolder ⊤ q.solderForm := fun x => hq.solder x (mem_univ _)
  have hχ := hb.energyCutoff.continuous
  have hv := hz.norm_v
  have hA : B.adjointGaugeBundle.SmoothConnection (⊤+1) z.A := hz.A.of_le le_top
  have hs : Continuous (fun x => ‖q.Fplus B z.A x‖) :=
    root (fun _ => norm_nonneg _) (smooth_norm_sd_curv_sq hB.rotationBundle hθ hB.adjointGaugeBundle hA)
  have ha : Continuous (fun x => ‖q.Fminus B z.A x‖) :=
    root (fun _ => norm_nonneg _) (smooth_norm_asd_curv_sq hB.rotationBundle hθ hB.adjointGaugeBundle hA)
  have hk := Equation.continuous_kineticDensity hB hq (hz.of_le le_top)
  have : IsLocallyFiniteMeasure q.metric.volumeMeasure := by
    rw [hg]
    exact hb.g.isLocallyFiniteMeasure
  have hi : ∀ {f : X → ℝ}, Continuous f → Integrable f q.metric.volumeMeasure :=
    fun {_} hf => hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨hχ, hv, hs, ha, hk, ?_, ?_, ?_, hi, ?_⟩
  · exact OrbitDistance.weighted hb hq ho hg hB hz
      (fun a => a.1 * a.2.1 ^ 2) (by fun_prop) (by simp)
  · exact OrbitDistance.weighted hb hq ho hg hB hz
      (fun a => a.1 * a.2.2 ^ 2) (by fun_prop) (by simp)
  · exact hk.add ((continuous_const.sub hχ).mul ((hv.pow _).add (hs.pow _)))
  · intro r ρ hr hx
    have h := OrbitDistance.weighted hb hq ho hg hB hz
      (fun a => a.1 ^ 8 * max 0 (a.2.1 - ρ)) (by fun_prop) (by simp)
    have hbound : ∀ᵐ x ∂q.metric.volumeMeasure, ‖r x‖ ≤ 1 :=
      Eventually.of_forall (fun x =>
        (Real.norm_of_nonneg (hx x).1).trans_le (hx x).2)
    exact ((hi h).bdd_mul hr.aestronglyMeasurable hbound).congr
      (Eventually.of_forall fun _ => (mul_assoc ..).symm)

variable {A C t : ℝ}

public theorem integrable_sd_partB
    (h : EstimateHypotheses b o q B z A C t) :
    Integrable (fun x => ‖DualityComponents.partB (q.Fplus B z.A x)‖ ^ 2) q.metric.volumeMeasure :=
  integrable_norm_node_sd_curv_sq h.bundle.rotationBundle
    (fun x => h.associatedEquation.good.solder x (mem_univ _)) h.bundle.adjointGaugeBundle
    (h.config.A.of_le le_top) (some 1)

public theorem integrable_sd_partH
    (h : EstimateHypotheses b o q B z A C t) :
    Integrable (fun x => ‖DualityComponents.partH (q.Fplus B z.A x)‖ ^ 2) q.metric.volumeMeasure := by
  have R := regular h.base h.associatedEquation.good h.associatedEquation.orient h.associatedEquation.metric h.bundle h.config
  have hall := R.integrable (R.sd.pow 2)
  exact (hall.sub (integrable_sd_partB h)).congr (Eventually.of_forall fun _ =>
    sub_eq_of_eq_add' (DualityComponents.parts.norm_sq_add _).symm)

end Yamabe.Localization.Energy.Regularity

end OAI

namespace OAI

/-!
# Densities are regular
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

namespace Yamabe.Localization.Energy
open Manifolds Monopole
open MeasureTheory Set Filter Topology
open scoped Yamabe.NormedInstances

venues X E
variable [CompactSpace X]
variable {b : HybridGeometry X} {o : Orientation X} {q : Equation X} {B : Bundle X SpinGaugeGroup} {z : Configuration X}

public theorem regular
    (hb : b.Regular o) (hq : q.RegularBackground B.rotationBundle)
    (ho : q.solderForm.orient = o) (hg : q.metric = b.g)
    (hB : B.Regular ⊤) (hz : B.SmoothConfig ⊤ z) : RegularDensities b q B z :=
  Regularity.regular hb hq ho hg hB hz

public theorem EstimateHypotheses.regular {A C t : ℝ}
    (h : EstimateHypotheses b o q B z A C t) : RegularDensities b q B z :=
  Energy.regular h.base h.associatedEquation.good h.associatedEquation.orient h.associatedEquation.metric h.bundle h.config

public theorem EstimateHypotheses.integrable_sd_partB {A C t : ℝ}
    (h : EstimateHypotheses b o q B z A C t) :
    Integrable (fun x => ‖DualityComponents.partB (q.Fplus B z.A x)‖ ^ 2) q.metric.volumeMeasure :=
  Regularity.integrable_sd_partB h

public theorem EstimateHypotheses.integrable_sd_partH {A C t : ℝ}
    (h : EstimateHypotheses b o q B z A C t) :
    Integrable (fun x => ‖DualityComponents.partH (q.Fplus B z.A x)‖ ^ 2) q.metric.volumeMeasure :=
  Regularity.integrable_sd_partH h

end Yamabe.Localization.Energy

end OAI
