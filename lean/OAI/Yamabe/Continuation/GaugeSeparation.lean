module

public import OAI.Yamabe.Continuation.SeparatingObservations
public import OAI.Yamabe.Continuation.TransportData
import OAI.Yamabe.Manifolds.Bundle.SobolevConfigs
import OAI.Yamabe.Gauge.SmoothGauges
import OAI.Yamabe.Manifolds.Bundle.FamilyParameters
import OAI.Yamabe.Manifolds.Bundle.ConfigRegularity
import OAI.Yamabe.Manifolds.Bundle.SobolevEmbedding
import OAI.Yamabe.Manifolds.ParameterDomains

namespace OAI

/-!
# Separation of gauge classes by countably many observations
-/

public section
noncomputable section

set_option maxSynthPendingDepth 8

open Filter Topology MeasureTheory Set

namespace Yamabe.Continuation.PerturbedEquations.Observations

open Manifolds
open scoped Yamabe.NormedInstances

venue X (Rn 4)
variable [CompactSpace X] [Boundaryless X]

open Monopole Sobolev Gauge TopologicalSpace

namespace FramedCover

variable {Q : Bundle X SO4} (s : FramedCover Q)
variable {B C : Bundle X SpinGaugeGroup} {u v : Configuration X}
variable {m : ℕ} [HighOrder m]

omit [Boundaryless X] in
private theorem continuous_matchingDistance (hB : B.Regular ⊤) (hr : B.rotationBundle = Q)
    (w : TransportValues X SpinGaugeGroup Spinor) :
    Continuous (fun x : ConfigurationSpace B m => s.transportData.matchingDistance (s.out B (configuration x)) w) := by
  have : Fact (B.Regular ⊤) := ⟨hB⟩
  let f (x : Param (ConfigurationSpace B m)) := configuration (Param.val x)
  have hm (x : Param (ConfigurationSpace B m)) : ∀ y, B.MixedConfig ⊤ m f x y :=
    sa_iff_xMix.mp (smooth_param_val x)
  have hf : B.ConfigFamily 0 f := fun x y =>
    (hm x y).configFamilyAt 0 le_top (by have := high_order m; omega)
  have hd : (B.pull Prod.snd).SmoothConfigOn 0 (fun z => f z.1 z.2) univ := by
    intro z _
    refine ⟨?_, (hf z.1 z.2).2⟩
    have h := Bundle.connectionFamilyWithin_param_iff_smoothConnectionWithin.mp (hf z.1 z.2).1
    exact h
  have hc := TransportData.continuous_matchingDistance
    (fun K i => s.continuousTransportAt_out hB hr isOpen_univ (fun _ _ => trivial) hd) w
  exact hc.comp Param.continuous_mk

omit [BorelSpace X] [Boundaryless X] in
private theorem matchingDistance_invariant [hB : Fact (B.Regular ⊤)] (hr : B.rotationBundle = Q)
    (g : SobolevGaugeGroup B (m+1)) (x : ConfigurationSpace B m) (w : TransportValues X SpinGaugeGroup Spinor) :
    s.transportData.matchingDistance (s.out B (configuration ((configurationAction B m).act g x))) w =
      s.transportData.matchingDistance (s.out B (configuration x)) w := by
  rw [config_configurationAction_act]
  have hg : B.Gauge B 1 g.val :=
    ⟨g.hSm (k := 1) (by have := high_order m; omega), g.rot⟩
  have h := s.agree_out hB.out hB.out hr hr (xSm_cfg x)
    isOpen_univ (Subset.refl univ) hg.smoothBundleMap.smoothBundleMapOn hg.rotationBundle (fun _ _ => rfl)
  exact (MatchingRule.matchingDistance_congr h.matchingDistance_zero w).symm

variable (m)

include m in
omit [Boundaryless X] in
private theorem countable_test_set {S : Set (Bundle X SpinGaugeGroup)} (hS : S.Countable) :
    ∃ p : ℕ → TransportValues X SpinGaugeGroup Spinor,
      ∀ B ∈ S, B.Regular ⊤ → B.rotationBundle = Q → ∀ u, B.SmoothConfig ⊤ u → ∀ z,
        (∀ n, s.transportData.matchingDistance (s.out B u) (p n) = s.transportData.matchingDistance z (p n)) →
          s.transportData.matchingDistance (s.out B u) z = 0 := by
  let T := {B ∈ S | B.Regular ⊤ ∧ B.rotationBundle = Q}
  have : Countable T := (hS.mono (show T ⊆ S from sep_subset _ _)).to_subtype
  have (B : T) : SecondCountableTopology (ConfigurationSpace B.val m) :=
    Bundle.secondCountableTopology_H m (fun x => Bundle.RegularWithin.configDifferences (B.property.2.1 x))
  let j (B : T) (x : ConfigurationSpace B.val m) := s.out B.val (configuration x)
  let a : TransportValues X SpinGaugeGroup Spinor := ⟨0, fun _ _ => 1⟩
  obtain ⟨p, hp⟩ := s.transportData.actionData.rule.exists_pivots s.transportData.pairMeasure j
    (fun B => s.continuous_matchingDistance B.property.2.1 B.property.2.2) a
  refine ⟨p, fun B hB hgood hr u hu z => ?_⟩
  have : Fact (B.Regular ⊤) := ⟨hgood⟩
  rw [← config_toConfigurationSpace (m := m) (sobolevConfig_of_xSm hu)]
  exact hp ⟨B, hB, hgood, hr⟩ _ z

include s in
omit [Boundaryless X] in
theorem separatingFamily_exists {S : Set (Bundle X SpinGaugeGroup)} (hS : S.Countable) :
    Nonempty (SeparatingFamily Q S m) := by
  obtain ⟨p, hp⟩ := s.countable_test_set m hS
  refine ⟨{
    values := fun B u n => s.transportData.matchingDistance (s.out B u) (p n)
    continuous := fun hr => continuous_pi (fun n => s.continuous_matchingDistance Fact.out hr (p n))
    invariant := fun hr g x => funext fun n => s.matchingDistance_invariant hr g x (p n)
    separates := ?_
    tendsto := fun hB hr hu hC hr' hv hD h =>
      tendsto_pi_nhds.mpr fun n => s.tendsto_off hB hr hu hC hr' hv hD h (p n)
  }⟩
  intro B C u v hB hC hr hr' hu hv hS he
  exact s.separates hB hC hr hr' hu hv
    (hp B hS hB hr u hu _ (congrFun he))

end FramedCover

end Yamabe.Continuation.PerturbedEquations.Observations

end

end

end OAI
