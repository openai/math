module
public import OAI.Yamabe.Manifolds.MeasuredManifold
public import OAI.Yamabe.Sobolev.Domain
public import OAI.Yamabe.Gauge.Configuration
public import OAI.Yamabe.Manifolds.Bundle.ConfigFamilies
public import OAI.Yamabe.Manifolds.FilterLimit.Space
import OAI.Yamabe.Manifolds.Bundle.SobolevConfigs
import OAI.Yamabe.Manifolds.ParameterDomains
import OAI.Yamabe.Manifolds.Bundle.SmoothConfigs

namespace OAI

public section
set_option autoImplicit false
set_option maxSynthPendingDepth 8
open scoped Yamabe.NormedInstances
namespace Yamabe.Gauge
open Manifolds Sobolev Monopole Filter Topology

sobModels X E
variable [CompactSpace X]
  {B : Bundle X SpinGaugeGroup}
  {ι : Type} {l : Filter ι} {c : ι → Configuration X} {c₀ : Configuration X}

/-- Smooth convergence implies Sobolev convergence. -/
theorem tendsto_toConfigurationSpace (hB : B.Regular ⊤) (m : ℕ) [HighOrder m]
    (h : ∀ x, B.ConfigFamilyAt ⊤ (FilterLimit.extend c c₀) (.limitPoint : FilterLimit l) x) :
    Tendsto (fun i => toConfigurationSpace B m (c i)) l (𝓝 (toConfigurationSpace B m c₀)) := by
  let : Fact (B.Regular ⊤) := ⟨hB⟩
  have := (sa_toConfigurationSpace (m := m) h).continuousAt
  exact FilterLimit.continuousAt_limitPoint.mp this

/-- Sobolev convergence at every high order implies smooth convergence when fields smooth. -/
theorem xfamA_top_of_tendsto (hB : B.Regular ⊤)
    (hs : ∀ᶠ i in l, B.SmoothConfig ⊤ (c i))
    (hs₀ : B.SmoothConfig ⊤ c₀)
    (m : ℕ)
    (ht : ∀ n ≥ m, Tendsto (fun i => toConfigurationSpace B (n+1) (c i)) l (𝓝 (toConfigurationSpace B (n+1) c₀))) :
    ∀ x, B.ConfigFamilyAt ⊤ (FilterLimit.extend c c₀) (.limitPoint : FilterLimit l) x := by
  let : Fact (B.Regular ⊤) := ⟨hB⟩
  let f : FilterLimit l → Configuration X := FilterLimit.extend c c₀
  have hnear : ∀ᶠ p in 𝓝 .limitPoint, B.SmoothConfig ⊤ (f p) :=
    FilterLimit.eventually_limitPoint.mpr ⟨hs₀, hs⟩
  intro x
  apply (Bundle.configFamilyAt_top (hB x)).mpr
  filter_upwards [(continuous_fst.tendsto ((.limitPoint : FilterLimit l), x)).eventually
    hnear.eventually_nhds] with ⟨p, z⟩ hsm k
  let n := k + m + 16
  let : HighOrder n := inferInstanceAs (HighOrder (k + m + 16))
  have hmix : ∀ x, B.MixedConfig ⊤ (n+1) f p x := by
    refine xMix_iff.mpr ⟨hsm.mono (fun _ => sobolevConfig_of_xSm), ?_⟩
    apply smooth_from_param _ p
    exact FilterLimit.continuous_iff.mpr (ht n (by omega))
  exact (hmix z).configFamilyAt k le_top (by omega)

end Yamabe.Gauge

end
end OAI
