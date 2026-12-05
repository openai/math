module

public import OAI.Yamabe.Sobolev.Domain
public import OAI.Yamabe.Gauge.Configuration
public import OAI.Yamabe.Manifolds.Bundle.SmoothConvergence
import OAI.Yamabe.Manifolds.Bundle.SobolevConfigs
import OAI.Yamabe.Manifolds.Bundle.ConvergentFamilies
import OAI.Yamabe.Manifolds.ParameterDomains

namespace OAI

/-! Smooth and Sobolev convergence -/

public section

set_option autoImplicit false

namespace Yamabe.Manifolds.Bundle

open Monopole Filter Topology Yamabe.Gauge Yamabe.Sobolev

sobModels X E
variable [CompactSpace X]
variable {B : Bundle X SpinGaugeGroup} [Fact (B.Regular ⊤)]
variable {I : Type} {l : Filter I}

theorem ConfigConverges.tendsto_toXC {z : I → Configuration X} {z₀ : Configuration X}
    (h : B.ConfigConverges l ⊤ z z₀) (m : ℕ) [HighOrder m] :
    Tendsto (fun i => toConfigurationSpace B m (z i)) l (𝓝 (toConfigurationSpace B m z₀)) := by
  have ha := sa_toConfigurationSpace (m := m) h.configFamilyAt
  exact without_expected_type FilterLimit.continuousAt_limitPoint.mp ha.continuousAt

theorem configConverges_of_sobolev {m k : ℕ} [HighOrder m] {y : I → ConfigurationSpace B m}
    {y₀ : ConfigurationSpace B m}
    (h : Tendsto y l (𝓝 y₀)) (hk : k + 3 ≤ m) :
    B.ConfigConverges l k (Yamabe.Gauge.configuration ∘ y) (Yamabe.Gauge.configuration y₀) := by
  have ha : Smooth ⊤ (FilterLimit.extend (l := l) y y₀) :=
    smooth_from_param (FilterLimit.continuous_extend.mpr h)
  apply Bundle.configConverges_iff_configFamilyAt.mpr
  have he : FilterLimit.extend (l := l) (Yamabe.Gauge.configuration ∘ y) (Yamabe.Gauge.configuration y₀) =
      (fun p => Yamabe.Gauge.configuration (FilterLimit.extend y y₀ p)) := by
    funext p
    cases p <;> rfl
  rw [he]
  exact fun x => (sa_iff_xMix.mp (ha .limitPoint) x).configFamilyAt k le_top hk

end Yamabe.Manifolds.Bundle

end
end OAI
