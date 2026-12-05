module

public import OAI.Yamabe.Localization.CylinderTraceTest
import OAI.Yamabe.TorusCap.TraceInterfaceMotion

namespace OAI

set_option autoImplicit false

namespace Yamabe.Localization.Seam

open Monopole TorusCap Filter Topology

/-- For fixed branch and cap center, the seam test is closed. -/
public theorem TraceTest.lim {I : Type*} {L : Filter I} [L.NeBot]
    {tx : Bool} {φ : TorusAngles} {θ : I → TorusAngles} {h : I → ℝ} {u v : I → TangentialTrace}
    {θ₀ h₀ u₀ v₀}
    (hθ : Tendsto θ L (𝓝 θ₀)) (hh : Tendsto h L (𝓝 h₀))
    (hu : Tendsto u L (𝓝 u₀)) (hv : Tendsto v L (𝓝 v₀))
    (ev : ∀ᶠ i in L, TraceTest tx φ (θ i) (h i) (u i) (v i)) :
    TraceTest tx φ θ₀ h₀ u₀ v₀ := by
  cases tx
  · change ∀ᶠ i in L, Supported (θ i) (u i) ∧ v i = referenceTrace φ at ev
    show Supported θ₀ u₀ ∧ v₀ = referenceTrace φ
    exact ⟨isClosed_supported.mem_of_tendsto (hθ.prodMk_nhds hu)
      (ev.mono fun _ hi => hi.1),
      (isClosed_singleton (X := TangentialTrace) (x := referenceTrace φ)).mem_of_tendsto hv
        (ev.mono fun _ hi => hi.2)⟩
  · change ∀ᶠ i in L, θ i = φ ∧ Transmission φ (h i) (u i) (v i) at ev
    show θ₀ = φ ∧ Transmission φ h₀ u₀ v₀
    exact ⟨(isClosed_singleton (X := TorusAngles) (x := φ)).mem_of_tendsto hθ
      (ev.mono fun _ hi => hi.1),
      (isClosed_transmission φ).mem_of_tendsto (hh.prodMk_nhds (hu.prodMk_nhds hv))
        (ev.mono fun _ hi => hi.2)⟩

end Yamabe.Localization.Seam

end OAI
