module

public import OAI.Yamabe.Gauge.ConfigurationAction
public import OAI.Yamabe.Gauge.TransportRegularity
public import OAI.Yamabe.Sobolev.Domain
import OAI.Yamabe.Gauge.TransportBootstrap
import OAI.Yamabe.Gauge.MatrixEstimates
import OAI.Yamabe.Gauge.RegularAction
import OAI.Yamabe.Manifolds.Bundle.SobolevConfigs
import OAI.Yamabe.Gauge.SmoothGauges
import OAI.Yamabe.Manifolds.Bundle.Tensors
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

namespace OAI

namespace Yamabe.Gauge

open Proper

open Manifolds Monopole Sobolev Filter
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

sobModels X E
variable [HasBoundaryCharts X ⊤] [CompactSpace X]
variable {B : Bundle X SpinGaugeGroup} [Fact (B.Regular ⊤)] {m : ℕ} [HighOrder m]

include E in
omit [HasBoundaryCharts X ⊤] in
private theorem reg (g : SobolevGaugeGroup B (m+1)) : B.SmoothBundleMap B 1 g.val :=
  g.hSm (k := 1) (by have := high_order m; omega)

private def sol (B : Bundle X SpinGaugeGroup) (m : ℕ)
    (p : ConfigurationSpace B m × ConfigurationSpace B m)
    (σ : X → Spinor →L[ℝ] Spinor) : Prop :=
  ∃ g, B.SmoothBundleMap B 1 g ∧ (∀ x, SpinGaugeGroup.rot (g x) = 1) ∧
    B.act B g (configuration p.1) = configuration p.2 ∧ σ = fun x => (SpinGaugeGroup.pos (g x)).toContinuousLinearMap

omit [HasBoundaryCharts X ⊤] in
private theorem bootstrap :
    Bootstrap (B.positiveSpinors.hom B.positiveSpinors) m (sol B m) := by
  have h : B.Regular ⊤ := Fact.out
  have h1 : B.Regular 1 := h.of_le le_top
  have hp : B.positiveSpinors.Regular ⊤ := h.push SpinGaugeGroup.pos
  refine Bootstrap.of_pots (hp.hom hp) B.adjointGaugeBundle Spinor.gauge.dLie (fun p => (configuration p).A)
    (fun p x => (xMix_cfg p x).1) ?_ ?_
  · intro r p
    have hh : configuration (r • p) - configuration (0 : ConfigurationSpace B m) = r • (configuration p - configuration (0 : ConfigurationSpace B m)) := by
      rw [config_sub_config, config_sub_config, sub_zero, sub_zero]
      rfl
    exact congrArg Configuration.A hh
  · intro x
    filter_upwards [(h1 x).eventually_frame] with y hy
    rintro p _ ⟨g, hg, hr, he, rfl⟩ v
    exact framed_derivative h1 hy (hg y) hr he v

private theorem estimate :
    Estimate (transport (configurationAction B m) SobolevGaugeGroup.matrix) ((B.positiveSpinors.hom B.positiveSpinors).lower (m+1) m) := by
  refine bootstrap.estimate ?_ ?_
  · intro x
    have hc : Continuous (fun u : SpinGaugeGroup => (SpinGaugeGroup.pos u).toContinuousLinearMap) :=
      SpinGaugeGroup.pos.smooth.cle_coe.continuous
    obtain ⟨C, hC⟩ := isCompact_univ.bddAbove_image hc.norm.continuousOn
    refine ⟨C, ?_⟩
    rintro p _ ⟨g, -, -, -, rfl⟩
    exact hC ⟨g x, Set.mem_univ _, rfl⟩
  · rintro p _ ⟨g, hg, rfl⟩
    exact ⟨g.val, reg g, g.rot, by rw [← config_configurationAction_act, hg], rfl⟩

variable (B m) in
public theorem configurationAction_good : (configurationAction B m).Regular := by
  obtain ⟨r, hr⟩ := exists_configurationAction_rep B m
  obtain ⟨f, hf⟩ := SobolevGaugeGroup.exists_lower B (m+1) m (Nat.le_succ _)
  refine estimate.good (SobolevGaugeGroup.isClosedEmbedding_matrix B _) (SobolevGaugeGroup.isClosedEmbedding_matrix B _)
    r ?_ (configurationAction_rep_good B m) (HasBumps.of_bump _)
  intro g
  refine ⟨f g, HilbertSections.ext (fun x => ?_), hr g (f g) (hf g).symm⟩
  have hp : B.positiveSpinors.Regular ⊤ := (show B.Regular ⊤ from Fact.out).push SpinGaugeGroup.pos
  rw [Bundle.lower_apply (hp.hom hp) (Nat.le_succ _), SobolevGaugeGroup.matrix_apply, SobolevGaugeGroup.matrix_apply, hf]

public theorem configurationAction_unique [PreconnectedSpace X]
    (x₀ : X) {g : SobolevGaugeGroup B (m+1)} {y : ConfigurationSpace B m}
    (h : (configurationAction B m).act g y = y) (hg : g x₀ = 1) :
    g = 1 :=
  SobolevGaugeGroup.val_injective (unique_stabilizer
    ((sobolevConfig_config y).xSm_of_le 0 (by have := high_order m; omega))
    (reg g) g.rot (by rw [← config_configurationAction_act, h]) x₀ hg)

public theorem lift_transport {c d : Configuration X} {u : X → SpinGaugeGroup}
    (hm : 20 ≤ m) (hc : SobolevConfig B m c) (hd : SobolevConfig B m d)
    (hu : B.SmoothBundleMap B 1 u) (hr : ∀ x, SpinGaugeGroup.rot (u x) = 1) (he : B.act B u c = d) :
    ∃ g : SobolevGaugeGroup B (m+1), g.val = u := by
  have hs : sol B m (toConfigurationSpace B m c, toConfigurationSpace B m d) (fun x => SpinGaugeGroup.pos (u x)) := by
    refine ⟨u, hu, hr, ?_, rfl⟩
    simpa only [config_toConfigurationSpace hc, config_toConfigurationSpace hd] using he
  have hm' : 16 + 3 ≤ m := by omega
  have hh := smooth_transport (hc.xSm_of_le _ hm') (hd.xSm_of_le _ hm') hu hr he
  exact ⟨⟨u, hr, bootstrap.regular hs (matrix_reg SpinGaugeGroup.pos hh)⟩, rfl⟩

end Yamabe.Gauge

end OAI
