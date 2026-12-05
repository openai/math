module
public import OAI.Yamabe.Manifolds.MeasuredManifold
public import OAI.Yamabe.Sobolev.Domain
public import OAI.Yamabe.Gauge.MonopoleMap
public import OAI.Yamabe.Gauge.ConfigurationAction

namespace OAI

@[expose] public section
set_option autoImplicit false
set_option maxSynthPendingDepth 8
open scoped Yamabe.NormedInstances
namespace Yamabe.Gauge
open Manifolds Sobolev Monopole Filter Topology

sobModels X E
variable [CompactSpace X]

/-- Interior smoothing property up to a Dirichlet gauge. -/
def Smoothable (B : Bundle X SpinGaugeGroup) (q : Equation X) (s : Set X) (m : ℕ) : Prop :=
  ∀ [Fact (B.Regular ⊤)] [HighOrder m] (x : ConfigurationSpace B (m+1)), monopoleMap B q m x = 0 →
    ∃ᶠ g : SobolevGaugeGroup B (m+2) in 𝓝 1, (∀ p ∈ s, g p = 1) ∧
      ∀ p, Inside p → B.SmoothConfigAt ⊤ (configuration ((configurationAction B (m+1)).act g x)) p

end Yamabe.Gauge

end

end OAI
